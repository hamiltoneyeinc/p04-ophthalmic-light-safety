"""Project P04 — Sandboxed Multi-Physics Verification Worker (runs inside bwrap --unshare-net).

Independent non-circular falsifiers for Ophthalmic Light-Safety & Pediatric RLRL Exposure Bounds:
1. Frozen analytical predictions check (pediatric irradiance amplification & scan-stall ratios).
2. Independent float64 JAX non-paraxial 3D vector-Snell reduced-eye ray tracer (pediatric 14.5 mm
   vs adult 17.0 mm focal length, chief-ray & finite-pupil 3.0 mm spherical-aberration check).
3. 4D continuous operating-box adversarial verification (50,000 Halton quasi-random samples +
   32 multi-start SciPy L-BFGS-B continuous maximizations over (Phi, f_eye, alpha, t/w_t)) proving
   zero numerical violation of Lean's whole-box worst-case corner theorem.
4. Pediatric RLRL (650 nm, 180 s) parametric exposure audit table & scan-stall fault amplification
   audit (using explicitly parameterized thermal/photochemical ceiling inputs — never fabricating
   copyrighted ISO/ANSI tables).
5. Lumped Pennes bio-heat ODE cross-check (JAX float64 RK4 at N=200, 400, 800 + SciPy DOP853 vs
   Lean's proved `pennesTempRise`).
6. Independent 2D axisymmetric (r, z) 4-layer RPE-Choroid Pennes Bio-Heat conservative finite-volume
   PDE solver (`scipy.sparse.linalg.spsolve`) on exact-bisection interface-aligned meshes
   (20x20 -> 40x40 -> 80x80, uniform r21 = r32 = 2.0):
   - Celik/NASA 3-grid GCI <= 1.0% and global energy conservation <= 1e-9.
   - Equal-irradiance spot-diameter sweep (25, 50, 100, 250, 500, 1000 um) deriving lateral-conduction
     extended-source scaling (the physical origin of C_E) and contrasting with equal-(Phi/d_ret) scaling
     (Lean's diameter-cooled thermal hazard ratio) and lumped ODE breakdown.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import jax
import jax.numpy as jnp
import numpy as np
from scipy import sparse
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
from scipy.sparse.linalg import spsolve

jax.config.update("jax_enable_x64", True)

EXPECTED_PATH = Path(__file__).resolve().parent / "expected.json"


def halton_sequence(n: int, dim: int) -> np.ndarray:
    primes = [2, 3, 5, 7, 11, 13]
    out = np.zeros((n, dim), dtype=np.float64)
    for d in range(dim):
        b = primes[d]
        for i in range(n):
            f = 1.0
            r = 0.0
            idx = i + 1
            while idx > 0:
                f /= b
                r += f * (idx % b)
                idx //= b
            out[i, d] = r
    return out


def jax_reduced_eye_ray_trace(f_eye: float, alpha_rad: float, pupil_diam_m: float = 0.003, n_eye: float = 1.336) -> dict:
    """Exact 3D non-paraxial vector Snell ray trace through a spherical reduced-eye cornea.

    Reduced eye geometry:
      - Corneal anterior radius R_c = (n_eye - 1) * f_eye (so nodal point is at z = R_c, anterior focal length = f_eye).
      - Corneal surface: x^2 + y^2 + (z - R_c)^2 = R_c^2 (vertex at z = 0).
      - Retina plane at posterior paraxial focus z_ret = n_eye * f_eye.
    Traces a collimated cone of half-angle theta = alpha_rad / 2 (chief ray + marginal ring across pupil).
    """
    R_c = (n_eye - 1.0) * f_eye
    z_ret = n_eye * f_eye
    half_angle = 0.5 * alpha_rad

    def trace_ray(x0: jnp.ndarray, y0: jnp.ndarray, theta_x: jnp.ndarray, theta_y: jnp.ndarray) -> tuple[jnp.ndarray, jnp.ndarray]:
        # Direction cosines in air (n1 = 1.0)
        sx = jnp.sin(theta_x) * jnp.cos(theta_y)
        sy = jnp.sin(theta_y)
        sz = jnp.sqrt(jnp.maximum(1.0 - sx * sx - sy * sy, 1e-15))
        d = jnp.stack([sx, sy, sz], axis=-1)
        # Ray passes through (x0, y0, 0) in pupil/vertex tangent plane (for chief ray at nodal point, choose x0,y0 so it hits nodal!)
        # Actually, entrance pupil at z = 0 with ray origin at z = -0.002 m aiming through (x0, y0, 0):
        p0 = jnp.stack([x0, y0, jnp.zeros_like(x0)], axis=-1)
        center = jnp.array([0.0, 0.0, R_c])
        oc = p0 - center
        b = jnp.sum(oc * d, axis=-1)
        c = jnp.sum(oc * oc, axis=-1) - R_c * R_c
        disc = jnp.maximum(b * b - c, 1e-18)
        # Anterior hemisphere intersection: smaller t (closest to z = 0)
        t_hit = -b - jnp.sqrt(disc)
        p_hit = p0 + t_hit[..., None] * d
        # Outward normal points toward -z at vertex: (p_hit - center) / R_c
        n_out = (p_hit - center) / R_c
        # Incident ray enters from air -> n_out . d < 0; flip normal to oppose d
        cos_i = -jnp.sum(n_out * d, axis=-1)
        eta = 1.0 / n_eye
        sin2_t = eta * eta * jnp.maximum(1.0 - cos_i * cos_i, 0.0)
        cos_t = jnp.sqrt(jnp.maximum(1.0 - sin2_t, 1e-18))
        d_refr = eta * d + (eta * cos_i - cos_t)[..., None] * n_out
        t_ret = (z_ret - p_hit[..., 2]) / d_refr[..., 2]
        p_ret = p_hit + t_ret[..., None] * d_refr
        return p_ret[..., 0], p_ret[..., 1]

    # 1. Chief ray passing through nodal point (0, 0, R_c): at z = 0, x0 = -R_c * tan(half_angle)
    x_nodal = jnp.array([-R_c * math.tan(half_angle), R_c * math.tan(half_angle)])
    y_nodal = jnp.zeros_like(x_nodal)
    tx_nodal = jnp.array([half_angle, -half_angle])
    ty_nodal = jnp.zeros_like(tx_nodal)
    rx_chief, _ = trace_ray(x_nodal, y_nodal, tx_nodal, ty_nodal)
    d_ret_chief = float(jnp.abs(rx_chief[0] - rx_chief[1]))

    # 2. Finite-pupil bundle (17x17 aperture x 17x17 angular cone = non-paraxial irradiance distribution)
    r_p = 0.5 * pupil_diam_m
    lin = jnp.linspace(-r_p, r_p, 17)
    px, py = jnp.meshgrid(lin, lin)
    pmask = (px * px + py * py) <= r_p * r_p
    px_f, py_f = px[pmask], py[pmask]

    # 2a. On-axis collimated pupil focusing check (directly sensitive to Snell refraction!)
    rx_ax, ry_ax = trace_ray(px_f, py_f, jnp.zeros_like(px_f), jnp.zeros_like(py_f))
    r_ax_rms = float(jnp.sqrt(jnp.mean(rx_ax * rx_ax + ry_ax * ry_ax)))
    # Paraxial small-pupil ring (r_p_small = 0.05 mm) must focus sharply to z_ret
    lin_s = jnp.linspace(-5e-5, 5e-5, 9)
    spx, spy = jnp.meshgrid(lin_s, lin_s)
    smask = (spx * spx + spy * spy) <= (5e-5) ** 2
    rx_sm, ry_sm = trace_ray(spx[smask], spy[smask], jnp.zeros_like(spx[smask]), jnp.zeros_like(spy[smask]))
    r_parax_focus_rms = float(jnp.sqrt(jnp.mean(rx_sm * rx_sm + ry_sm * ry_sm)))
    # Unrefracted straight-line baseline for same 0.05 mm pupil: r_unrefr_rms = 5e-5 / sqrt(2) ~ 3.5e-5 m
    r_unrefr_small_rms = float(jnp.sqrt(jnp.mean(spx[smask] ** 2 + spy[smask] ** 2)))

    alin = jnp.linspace(-half_angle, half_angle, 17)
    ax, ay = jnp.meshgrid(alin, alin)
    amask = (ax * ax + ay * ay) <= half_angle * half_angle
    ax_f, ay_f = ax[amask], ay[amask]

    PX = jnp.repeat(px_f, ax_f.shape[0])
    PY = jnp.repeat(py_f, ax_f.shape[0])
    AX = jnp.tile(ax_f, px_f.shape[0])
    AY = jnp.tile(ay_f, px_f.shape[0])
    rx_all, ry_all = trace_ray(PX, PY, AX, AY)
    r_ret_all = jnp.sqrt(rx_all * rx_all + ry_all * ry_all)
    # 90% encircled energy radius, RMS radius, and central-core ray flux density (within r <= 0.25 * paraxial radius)
    r90 = float(jnp.quantile(r_ret_all, 0.90))
    r_rms = float(jnp.sqrt(jnp.mean(r_ret_all * r_ret_all)))
    d_eff_rms = 2.0 * math.sqrt(2.0) * r_rms
    d_eff_90 = 2.0 * r90 / math.sqrt(0.90)
    r_core = 0.25 * (0.5 * f_eye * alpha_rad)
    core_frac = float(jnp.mean(r_ret_all <= r_core))
    core_rel_irrad = core_frac / (math.pi * r_core * r_core)  # 1/m^2 normalized core irradiance
    return {
        "f_eye_m": f_eye,
        "R_c_m": R_c,
        "z_ret_m": z_ret,
        "alpha_rad": alpha_rad,
        "d_ret_paraxial_m": f_eye * alpha_rad,
        "d_ret_chief_snell_m": d_ret_chief,
        "r_on_axis_3mm_rms_m": r_ax_rms,
        "r_parax_focus_50um_rms_m": r_parax_focus_rms,
        "r_unrefr_50um_rms_m": r_unrefr_small_rms,
        "refraction_focus_compression_ratio": r_unrefr_small_rms / max(r_parax_focus_rms, 1e-18),
        "d_ret_finite_pupil_rms_m": d_eff_rms,
        "d_ret_finite_pupil_r90_m": d_eff_90,
        "core_normalized_irradiance_inv_m2": core_rel_irrad,
        "n_rays_traced": int(PX.shape[0]),
    }


def run_4d_adversarial_box_check() -> dict:
    """Verify Lean's whole_box_thermal_safety_iff and whole_box_photochemical_safety_iff over 4D continuous box."""
    # Realistic pediatric-to-adult RLRL/ophthalmic operating box:
    # Phi_eye in [0.05e-3, 1.2e-3] W, f_eye in [0.0145, 0.0190] m, alpha in [0.0015, 0.050] rad,
    # t in [10.0, 180.0] s, w_t in [1.0, 4.0]
    K_th = 15.0    # W/m parameterized thermal ceiling constant (~0.38 mW into 25.5 um adult alpha_min spot)
    Q_lim = 1.0e7  # J/m^2 parameterized photochemical radiant exposure ceiling (1000 J/cm^2)

    Phi_lo, Phi_hi = 0.05e-3, 1.2e-3
    f_lo, f_hi = 0.0145, 0.0190
    a_lo, a_hi = 0.0015, 0.100
    t_lo, t_hi = 10.0, 180.0
    w_lo, w_hi = 1.0, 4.0

    def H_th(Phi, f, a, w):
        return (Phi * w) / (K_th * f * a)

    def H_ph(Phi, f, a, t):
        E = 4.0 * Phi / (math.pi * (f * a) ** 2)
        return (E * t) / Q_lim

    H_th_corner = H_th(Phi_hi, f_lo, a_lo, w_hi)
    H_ph_corner = H_ph(Phi_hi, f_lo, a_lo, t_hi)

    u = halton_sequence(50000, 4)
    Phi_s = Phi_lo + u[:, 0] * (Phi_hi - Phi_lo)
    f_s = f_lo + u[:, 1] * (f_hi - f_lo)
    a_s = a_lo + u[:, 2] * (a_hi - a_lo)
    t_s = t_lo + u[:, 3] * (t_hi - t_lo)
    w_s = w_lo + u[:, 3] * (w_hi - w_lo)

    th_vals = H_th(Phi_s, f_s, a_s, w_s)
    ph_vals = H_ph(Phi_s, f_s, a_s, t_s)

    max_th_sample = float(np.max(th_vals))
    max_ph_sample = float(np.max(ph_vals))

    # Multi-start continuous L-BFGS-B maximization (normalized [0, 1]^4 variables)
    rng = np.random.default_rng(20261209)
    opt_th_max = -1.0
    opt_ph_max = -1.0
    for _ in range(32):
        x0 = rng.random(4)
        res_th = minimize(
            lambda z: -H_th(
                Phi_lo + z[0] * (Phi_hi - Phi_lo),
                f_lo + z[1] * (f_hi - f_lo),
                a_lo + z[2] * (a_hi - a_lo),
                w_lo + z[3] * (w_hi - w_lo),
            ),
            x0,
            method="L-BFGS-B",
            bounds=[(0.0, 1.0)] * 4,
            options={"ftol": 1e-15, "gtol": 1e-15},
        )
        opt_th_max = max(opt_th_max, float(-res_th.fun))

        res_ph = minimize(
            lambda z: -H_ph(
                Phi_lo + z[0] * (Phi_hi - Phi_lo),
                f_lo + z[1] * (f_hi - f_lo),
                a_lo + z[2] * (a_hi - a_lo),
                t_lo + z[3] * (t_hi - t_lo),
            ),
            x0,
            method="L-BFGS-B",
            bounds=[(0.0, 1.0)] * 4,
            options={"ftol": 1e-15, "gtol": 1e-15},
        )
        opt_ph_max = max(opt_ph_max, float(-res_ph.fun))

    excess_th = max(max_th_sample, opt_th_max) - H_th_corner
    excess_ph = max(max_ph_sample, opt_ph_max) - H_ph_corner
    return {
        "n_halton_samples": 50000,
        "n_lbfgs_starts": 32,
        "H_th_corner": H_th_corner,
        "H_th_max_sample": max_th_sample,
        "H_th_max_opt": opt_th_max,
        "H_th_excess": excess_th,
        "H_ph_corner": H_ph_corner,
        "H_ph_max_sample": max_ph_sample,
        "H_ph_max_opt": opt_ph_max,
        "H_ph_excess": excess_ph,
        "max_excess": max(excess_th, excess_ph),
    }


def run_rlrl_and_scan_stall_audits() -> dict:
    """Parametric pediatric RLRL (650 nm, 180 s) & scan-stall audit tables.

    Explicitly parameterized: corneal power Phi0, ocular transmittance tau_oc = 0.85 at 650 nm,
    pediatric f_eye = 14.5 mm vs adult f_eye = 17.0 mm, and angular subtense alpha.
    Note: ISO 15004-2:2024 and ANSI Z80.36:2021 standard tables are copyrighted licensed standards; we report exact
    physical retinal irradiance E_ret (W/m^2), radiant exposure Q_ret (J/m^2 = 1e-4 J/cm^2),
    and diameter-normalized linear power density Phi_eye/d_ret (W/m), alongside illustrative
    parameterized reference thresholds from published open literature (ICNIRP 2013 / Delori 2007).
    """
    tau_oc = 0.85
    t_rlrl = 180.0
    # Illustrative literature-grounded parameterized reference limits at 650 nm, 180 s (not a substitute for licensed standard lookup):
    # At 650 nm (long-wavelength red, photochemical weighting B(650) << 1; thermal mechanism dominates in ICNIRP 2013,
    # while Ostrin & Schill 2024 also assessed photochemical & thermal MPEs for 180 s viewing across 0.2-1.2 mW):
    # Thermal linear power-per-diameter reference K_th_ref = 15.0 W/m (~0.3825 mW intraocular into 25.5 um alpha_min spot at 17 mm eye)
    # Photochemical-equivalent radiant exposure reference Q_ref = 1.0e7 J/m^2 (1000 J/cm^2) for illustrative ratio comparison.
    K_th_ref = 15.0  # W/m (parameterized illustrative reference, ~0.3825 mW / 25.5 um)
    Q_ref = 1.0e7    # J/m^2 = 1000 J/cm^2 (parameterized illustrative reference)

    rlrl_rows = []
    for label, Phi0_mW, alpha_mrad in [
        ("RLRL-Low-Extended (0.20 mW, 5.0 mrad)", 0.20, 5.0),
        ("RLRL-Typical-Extended (0.60 mW, 5.0 mrad)", 0.60, 5.0),
        ("RLRL-High-Extended (1.20 mW, 5.0 mrad)", 1.20, 5.0),
        ("RLRL-Compact-Spot (0.60 mW, 1.5 mrad)", 0.60, 1.5),
        ("RLRL-High-Compact (1.20 mW, 1.5 mrad)", 1.20, 1.5),
    ]:
        Phi_eye = tau_oc * Phi0_mW * 1e-3
        alpha = alpha_mrad * 1e-3
        row = {"scenario": label, "Phi0_mW": Phi0_mW, "alpha_mrad": alpha_mrad}
        for tag, f_eye in [("adult_17mm", 0.0170), ("ped_14p5mm", 0.0145)]:
            d_ret = f_eye * alpha
            E_ret = 4.0 * Phi_eye / (math.pi * d_ret * d_ret)
            Q_ret = E_ret * t_rlrl
            lin_pow = Phi_eye / d_ret
            row[tag] = {
                "d_ret_um": d_ret * 1e6,
                "E_ret_W_m2": E_ret,
                "E_ret_mW_cm2": E_ret * 0.1,
                "Q_ret_J_cm2": Q_ret * 1e-4,
                "Phi_per_d_W_m": lin_pow,
                "H_th_param": lin_pow / K_th_ref,
                "H_ph_param": Q_ret / Q_ref,
            }
        row["ped_over_adult_E_ratio"] = row["ped_14p5mm"]["E_ret_W_m2"] / row["adult_17mm"]["E_ret_W_m2"]
        row["ped_over_adult_Hth_ratio"] = row["ped_14p5mm"]["H_th_param"] / row["adult_17mm"]["H_th_param"]
        rlrl_rows.append(row)

    # Conditional 2D circular-footprint subtense reduction ratios (alpha_ext -> alpha_stall at fixed power & duration;
    # note: a 1D linear scan sweep has local dwell ratio alpha_scan/alpha_stall rather than squared)
    stall_rows = []
    for name, alpha_scan_mrad, alpha_stall_mrad in [
        ("2D Extended 20 -> 1.5 mrad (conditional)", 20.0, 1.5),
        ("2D Extended 50 -> 1.5 mrad (conditional)", 50.0, 1.5),
        ("2D Extended 100 -> 1.5 mrad (conditional)", 100.0, 1.5),
    ]:
        r_th = alpha_scan_mrad / alpha_stall_mrad
        r_ph = r_th * r_th
        stall_rows.append({
            "case": name,
            "alpha_scan_mrad": alpha_scan_mrad,
            "alpha_stall_mrad": alpha_stall_mrad,
            "thermal_jump_factor": r_th,
            "photochemical_jump_factor": r_ph,
        })

    return {
        "tau_oc": tau_oc,
        "t_rlrl_s": t_rlrl,
        "parameterized_K_th_ref_W_m": K_th_ref,
        "parameterized_Q_ref_J_m2": Q_ref,
        "rlrl_audit": rlrl_rows,
        "scan_stall_audit": stall_rows,
    }


def run_pennes_ode_crosscheck() -> dict:
    """Independent JAX float64 RK4 (N=200, 400, 800) + SciPy DOP853 vs Lean `pennesTempRise`."""
    P_abs = 0.5e-3   # W (0.5 mW absorbed)
    G_perf = 2.5e-4  # W/K (steady-state rise = 2.0 K)
    C_th = 2.5e-4    # J/K (thermal time constant tau = 1.0 s)
    T_end = 10.0

    def exact_dT(t):
        return (P_abs / G_perf) * (1.0 - np.exp(-(G_perf / C_th) * t))

    def jax_rk4(n_steps: int) -> tuple[np.ndarray, np.ndarray]:
        dt = T_end / n_steps
        ts = jnp.linspace(0.0, T_end, n_steps + 1)

        def rhs(y):
            return (P_abs - G_perf * y) / C_th

        def step(y, _):
            k1 = rhs(y)
            k2 = rhs(y + 0.5 * dt * k1)
            k3 = rhs(y + 0.5 * dt * k2)
            k4 = rhs(y + dt * k3)
            y_next = y + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            return y_next, y_next

        _, ys = jax.lax.scan(step, jnp.array(0.0, dtype=jnp.float64), jnp.arange(n_steps))
        ys_full = jnp.concatenate([jnp.array([0.0], dtype=jnp.float64), ys])
        return np.asarray(ts), np.asarray(ys_full)

    errs = {}
    for n in (400, 800, 1600):
        ts, ys = jax_rk4(n)
        errs[n] = float(np.max(np.abs(ys - exact_dT(ts))))

    sol = solve_ivp(
        lambda t, y: [(P_abs - G_perf * y[0]) / C_th],
        (0.0, T_end),
        [0.0],
        method="DOP853",
        t_eval=np.linspace(0.0, T_end, 401),
        rtol=1e-12,
        atol=1e-14,
    )
    scipy_err = float(np.max(np.abs(sol.y[0] - exact_dT(sol.t))))
    return {
        "P_abs_W": P_abs,
        "G_perf_W_K": G_perf,
        "C_th_J_K": C_th,
        "T_inf_K": P_abs / G_perf,
        "tau_s": C_th / G_perf,
        "T_end_s": T_end,
        "rk4_err_N400_K": errs[400],
        "rk4_err_N800_K": errs[800],
        "rk4_err_N1600_K": errs[1600],
        "rk4_max_err_all_grids_K": max(errs.values()),
        "rk4_ratio_400_800": errs[400] / errs[800],
        "rk4_ratio_800_1600": errs[800] / errs[1600],
        "scipy_dop853_max_err_K": scipy_err,
    }


def _geom_edges(a: float, b: float, n: int, q: float, reverse: bool = False) -> np.ndarray:
    """n geometric parent intervals on [a, b] with growth ratio q (> 1 from a to b, or toward b if reverse)."""
    weights = np.array([q ** k for k in range(n)], dtype=np.float64)
    if reverse:
        weights = weights[::-1]
    cum = np.concatenate([[0.0], np.cumsum(weights)]) / np.sum(weights)
    return a + (b - a) * cum


def _geom_edges_match_first(a: float, b: float, n: int, h0: float) -> np.ndarray:
    """n geometric parent intervals on [a, b] whose first interval has exact width h0 (when n*h0 < b-a)."""
    L = b - a
    if n * h0 >= L:
        return np.linspace(a, b, n + 1)
    lo, hi = 1.0 + 1e-9, 10.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        s = h0 * (mid ** n - 1.0) / (mid - 1.0)
        if s < L:
            lo = mid
        else:
            hi = mid
    return _geom_edges(a, b, n, 0.5 * (lo + hi), reverse=False)


def _bisect_edges(parent_edges: np.ndarray, m: int) -> np.ndarray:
    """Exact uniform m-subdivision of every parent interval (exact r = 2.0 across m = 1, 2, 4)."""
    if m == 1:
        return parent_edges.copy()
    parts = [np.linspace(parent_edges[k], parent_edges[k + 1], m + 1)[:-1] for k in range(len(parent_edges) - 1)]
    parts.append(np.array([parent_edges[-1]], dtype=np.float64))
    return np.concatenate(parts)


def solve_2d_axisymmetric_bioheat(
    d_ret_m: float,
    E_ret_W_m2: float,
    refine_factor: int = 1,
    k_tissue: float = 0.60,
    w_choroid: float = 40000.0,
    rpe_abs_frac: float = 0.50,
) -> dict:
    """2D axisymmetric (r, z) 4-layer RPE-Choroid steady Pennes Bio-Heat conservative FV solver.

    Smoothly graded interface-aligned base 20x20 mesh with exact uniform m-bisection
    (refine_factor m = 1, 2, 4 -> 20x20, 40x40, 80x80; exact uniform r21 = r32 = 2.0):
    - Radial parent zones (20 parent cells):
        [0, a_spot]:     8 uniform cells (h0 = a_spot / 8)
        [a_spot, 3000um]: 12 smoothly graded cells matching first width h0 at r = a_spot (zero jump)
    - Axial z parent zones (20 parent cells):
        [0, 300 um]    Neural retina / anterior vitreous: 6 cells graded smoothly toward RPE (z=300 um)
        [300, 310 um]  RPE absorbing layer (10 um):       2 uniform cells (5 um base)
        [310, 560 um]  Perfused choroid (250 um):         7 cells graded smoothly from RPE (z=310 um)
        [560, 1260 um] Sclera (700 um):                   5 cells graded smoothly from choroid
    Boundary conditions:
      r = 0: symmetry (dT/dr = 0)
      r = R_max (3000 um), z = 0, z = Z_max (1260 um): Dirichlet dT = 0 (ambient ocular body temperature).
    """
    m = refine_factor
    a_spot = 0.5 * d_ret_m
    R_max = 3000e-6

    r_in_parent = np.linspace(0.0, a_spot, 9)
    r_out_parent = _geom_edges_match_first(a_spot, R_max, 12, a_spot / 8.0)
    r_parent = np.concatenate([r_in_parent, r_out_parent[1:]])

    z_ret_parent = _geom_edges(0.0, 300e-6, 6, 1.68, reverse=True)
    z_rpe_parent = np.linspace(300e-6, 310e-6, 3)
    z_cho_parent = _geom_edges(310e-6, 560e-6, 7, 1.48, reverse=False)
    z_scl_parent = _geom_edges(560e-6, 1260e-6, 5, 1.32, reverse=False)
    z_parent = np.concatenate([z_ret_parent, z_rpe_parent[1:], z_cho_parent[1:], z_scl_parent[1:]])

    r_edges = _bisect_edges(r_parent, m)
    z_edges = _bisect_edges(z_parent, m)

    nr = len(r_edges) - 1
    nz = len(z_edges) - 1
    r_c = 0.5 * (r_edges[:-1] + r_edges[1:])
    z_c = 0.5 * (z_edges[:-1] + z_edges[1:])
    dr = np.diff(r_edges)
    dz = np.diff(z_edges)
    # Cylindrical annular cross-section area pi * (r_{i+1/2}^2 - r_{i-1/2}^2)
    area_r = math.pi * (r_edges[1:] ** 2 - r_edges[:-1] ** 2)

    h_rpe = 10e-6
    z_rpe0 = 300e-6
    # Exact Beer-Lambert attenuation coefficient yielding rpe_abs_frac absorption across h_rpe:
    # 1 - exp(-mu_rpe * h_rpe) = rpe_abs_frac => mu_rpe = -ln(1 - rpe_abs_frac) / h_rpe
    mu_rpe = -math.log(1.0 - rpe_abs_frac) / h_rpe
    P_abs = rpe_abs_frac * E_ret_W_m2 * math.pi * a_spot * a_spot

    n_unk = nr * nz
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs = np.zeros(n_unk, dtype=np.float64)

    def idx(i: int, j: int) -> int:
        return i * nz + j

    # Track boundary & perfusion coefficients for exact energy-balance audit
    b_top = np.zeros(nr, dtype=np.float64)
    b_bot = np.zeros(nr, dtype=np.float64)
    b_out = np.zeros(nz, dtype=np.float64)
    perf_vol = np.zeros((nr, nz), dtype=np.float64)
    src_power = 0.0

    for i in range(nr):
        for j in range(nz):
            p = idx(i, j)
            vol = area_r[i] * dz[j]
            diag = 0.0

            # West face (r_{i-1/2}): symmetry at i == 0 (zero flux)
            if i > 0:
                g_w = k_tissue * (2.0 * math.pi * r_edges[i] * dz[j]) / (r_c[i] - r_c[i - 1])
                diag += g_w
                rows.append(p); cols.append(idx(i - 1, j)); vals.append(-g_w)

            # East face (r_{i+1/2}): Dirichlet dT = 0 at r = R_max
            if i < nr - 1:
                g_e = k_tissue * (2.0 * math.pi * r_edges[i + 1] * dz[j]) / (r_c[i + 1] - r_c[i])
                diag += g_e
                rows.append(p); cols.append(idx(i + 1, j)); vals.append(-g_e)
            else:
                g_e = k_tissue * (2.0 * math.pi * r_edges[i + 1] * dz[j]) / (R_max - r_c[i])
                diag += g_e
                b_out[j] = g_e

            # North face (z_{j-1/2}): Dirichlet dT = 0 at z = 0
            if j > 0:
                g_n = k_tissue * area_r[i] / (z_c[j] - z_c[j - 1])
                diag += g_n
                rows.append(p); cols.append(idx(i, j - 1)); vals.append(-g_n)
            else:
                g_n = k_tissue * area_r[i] / (z_c[j] - 0.0)
                diag += g_n
                b_top[i] = g_n

            # South face (z_{j+1/2}): Dirichlet dT = 0 at z = Z_max
            if j < nz - 1:
                g_s = k_tissue * area_r[i] / (z_c[j + 1] - z_c[j])
                diag += g_s
                rows.append(p); cols.append(idx(i, j + 1)); vals.append(-g_s)
            else:
                g_s = k_tissue * area_r[i] / (z_edges[-1] - z_c[j])
                diag += g_s
                b_bot[i] = g_s

            # Pennes perfusion sink in choroid: 310 um <= z_c <= 560 um
            if 310e-6 < z_c[j] < 560e-6:
                pv = w_choroid * vol
                diag += pv
                perf_vol[i, j] = pv

            # Exact cell-integrated Beer-Lambert RPE absorption source: r_c < a_spot and 300 um < z_c < 310 um
            if r_c[i] < a_spot and (300e-6 < z_c[j] < 310e-6):
                z_lo_loc = z_edges[j] - z_rpe0
                z_hi_loc = z_edges[j + 1] - z_rpe0
                abs_cell_flux = E_ret_W_m2 * (math.exp(-mu_rpe * z_lo_loc) - math.exp(-mu_rpe * z_hi_loc))
                p_cell = abs_cell_flux * area_r[i]
                rhs[p] = p_cell
                src_power += p_cell

            rows.append(p); cols.append(p); vals.append(diag)

    A = sparse.csc_matrix((vals, (rows, cols)), shape=(n_unk, n_unk))
    T = spsolve(A, rhs).reshape((nr, nz))

    # Exact discrete energy conservation check
    P_top = float(np.sum(b_top * T[:, 0]))
    P_bot = float(np.sum(b_bot * T[:, -1]))
    P_out = float(np.sum(b_out * T[-1, :]))
    P_perf = float(np.sum(perf_vol * T))
    P_sink_total = P_top + P_bot + P_out + P_perf
    rel_imbalance = abs(src_power - P_sink_total) / src_power

    # Center RPE peak temperature rise (at i=0, mid-RPE)
    rpe_mask = (z_c > 300e-6) & (z_c < 310e-6)
    T_peak = float(np.max(T))
    T_rpe_center = float(np.max(T[0, rpe_mask]))
    # Effective thermal conductance G_eff = P_abs / T_peak (W/K)
    G_eff = P_abs / T_peak
    # Carslaw-Jaeger two-sided infinite-medium thin-disk center benchmark: T_disk = (rpe_abs_frac * E_ret) * d_ret / (4 * k_tissue)
    T_carslaw_inf = (rpe_abs_frac * E_ret_W_m2) * d_ret_m / (4.0 * k_tissue)
    return {
        "d_ret_um": d_ret_m * 1e6,
        "E_ret_W_m2": E_ret_W_m2,
        "P_abs_W": P_abs,
        "nr": nr,
        "nz": nz,
        "refine_factor": m,
        "T_peak_K": T_peak,
        "T_rpe_center_K": T_rpe_center,
        "T_carslaw_inf_K": T_carslaw_inf,
        "G_eff_W_K": G_eff,
        "P_perf_frac": P_perf / src_power,
        "P_conduction_boundary_frac": (P_top + P_bot + P_out) / src_power,
        "energy_balance_rel_imbalance": rel_imbalance,
        "r_c_um": (r_c * 1e6).tolist() if m == 4 else None,
        "z_c_um": (z_c * 1e6).tolist() if m == 4 else None,
        "T_rpe_radial_K": T[:, np.argmax(T[0, :])].tolist() if m == 4 else None,
    }


def celik_gci(f3: float, f2: float, f1: float, r: float = 2.0) -> dict:
    """Exact Celik et al. (2008) 3-grid GCI for uniform refinement r21 = r32 = r."""
    e32 = f3 - f2
    e21 = f2 - f1
    monotone = (e32 * e21 > 0.0) and (abs(e21) < abs(e32))
    p_obs = math.log(abs(e32 / e21)) / math.log(r) if (abs(e21) > 0.0 and abs(e32) > 0.0) else 2.0
    p_eff = max(0.5, min(p_obs, 4.0))
    ea21 = abs(e21 / f1)
    ea32 = abs(e32 / f2)
    gci_fine = 1.25 * ea21 / (r ** p_eff - 1.0)
    gci_mid = 1.25 * ea32 / (r ** p_eff - 1.0)
    ar = gci_mid / ((r ** p_eff) * gci_fine) if gci_fine > 0 else 1.0
    f_ext = (r ** p_eff * f1 - f2) / (r ** p_eff - 1.0)
    return {
        "f3_coarse": f3,
        "f2_mid": f2,
        "f1_fine": f1,
        "r21": r,
        "r32": r,
        "monotone": monotone,
        "p_observed": p_obs,
        "ea21_rel": ea21,
        "gci_fine_rel": gci_fine,
        "gci_mid_rel": gci_mid,
        "asymptotic_ratio": ar,
        "f_extrapolated": f_ext,
    }


def main() -> None:
    expected = json.loads(EXPECTED_PATH.read_text(encoding="utf-8"))
    fp = expected["frozen_parameters"]
    tol = expected["tolerances"]

    # 1. Frozen analytical check
    amp_calc = (fp["f_adult_m"] / fp["f_pediatric_m"]) ** 2
    amp_abs_err = abs(amp_calc - fp["pediatric_amp_exact"])

    # 2. Independent JAX non-paraxial 3D Snell reduced-eye ray trace
    ray_alpha = 0.010  # 10 mrad extended source
    ray_ped = jax_reduced_eye_ray_trace(fp["f_pediatric_m"], ray_alpha, pupil_diam_m=0.003)
    ray_adult = jax_reduced_eye_ray_trace(fp["f_adult_m"], ray_alpha, pupil_diam_m=0.003)
    jax_chief_amp = (ray_adult["d_ret_chief_snell_m"] / ray_ped["d_ret_chief_snell_m"]) ** 2
    jax_finite_rms_amp = (ray_adult["d_ret_finite_pupil_rms_m"] / ray_ped["d_ret_finite_pupil_rms_m"]) ** 2
    jax_core_irrad_amp = ray_ped["core_normalized_irradiance_inv_m2"] / ray_adult["core_normalized_irradiance_inv_m2"]
    jax_chief_rel_err = abs(jax_chief_amp - amp_calc) / amp_calc
    jax_finite_rel_err = abs(jax_finite_rms_amp - amp_calc) / amp_calc
    jax_core_rel_err = abs(jax_core_irrad_amp - amp_calc) / amp_calc
    # Direct Snell refraction gate: on-axis 50 um collimated beam must focus at z_ret with >1000x compression vs unrefracted
    snell_refraction_focus_ok = (
        ray_ped["refraction_focus_compression_ratio"] > 1000.0
        and ray_adult["refraction_focus_compression_ratio"] > 1000.0
    )

    # Also test compact alpha = 1.5 mrad (RLRL small spot)
    ray_ped_small = jax_reduced_eye_ray_trace(fp["f_pediatric_m"], 0.0015, pupil_diam_m=0.003)
    ray_adult_small = jax_reduced_eye_ray_trace(fp["f_adult_m"], 0.0015, pupil_diam_m=0.003)
    jax_small_chief_amp = (ray_adult_small["d_ret_chief_snell_m"] / ray_ped_small["d_ret_chief_snell_m"]) ** 2

    # 3. 4D continuous-box adversarial check
    box4d = run_4d_adversarial_box_check()

    # 4. RLRL & scan-stall audits
    audits = run_rlrl_and_scan_stall_audits()

    # 5. Lumped Pennes ODE check
    ode_res = run_pennes_ode_crosscheck()

    # 6. Independent 2D Axisymmetric RPE-Choroid Bio-Heat FV Solver
    # 6a. 3-grid GCI at reference spot d_ret = 100 um, E_ret = 1000 W/m^2 (equal to 100 mW/cm^2)
    E_ref = 1000.0
    g_20 = solve_2d_axisymmetric_bioheat(100e-6, E_ref, refine_factor=1)
    g_40 = solve_2d_axisymmetric_bioheat(100e-6, E_ref, refine_factor=2)
    g_80 = solve_2d_axisymmetric_bioheat(100e-6, E_ref, refine_factor=4)
    gci_100 = celik_gci(g_20["T_peak_K"], g_40["T_peak_K"], g_80["T_peak_K"], r=2.0)

    # 6b. Equal-irradiance spot-diameter sweep (E_ret = 1000 W/m^2) on fine 80x80 grid
    spot_sweep_equal_E = []
    for d_um in (25.0, 50.0, 100.0, 250.0, 500.0, 1000.0):
        s = solve_2d_axisymmetric_bioheat(d_um * 1e-6, E_ref, refine_factor=4)
        # Drop large profile arrays except for 25, 100, 250, 1000 um
        if d_um not in (25.0, 100.0, 250.0, 1000.0):
            s["r_c_um"] = None; s["z_c_um"] = None; s["T_rpe_radial_K"] = None
        spot_sweep_equal_E.append(s)

    T_25 = next(s["T_peak_K"] for s in spot_sweep_equal_E if abs(s["d_ret_um"] - 25.0) < 1e-6)
    T_250 = next(s["T_peak_K"] for s in spot_sweep_equal_E if abs(s["d_ret_um"] - 250.0) < 1e-6)
    T_1000 = next(s["T_peak_K"] for s in spot_sweep_equal_E if abs(s["d_ret_um"] - 1000.0) < 1e-6)
    spot_ratio_250_25 = T_250 / T_25
    spot_ratio_1000_25 = T_1000 / T_25

    # 6c. Equal-(Phi / d_ret) sweep (Lean's diameter-cooled thermal hazard invariant H_th = const!)
    # Set Phi_eye / d_ret = 0.25 W/m (so E_ret = 4 * 0.25 / (pi * d_ret))
    lin_pow_const = 0.25  # W/m (e.g., 0.025 mW into 100 um -> 0.25 W/m; wait: 25 mW into 100 mm = 0.25 W/m, 25 uW into 100 um -> 0.25 W/m; use 2.5 W/m -> 0.25 mW into 100 um)
    lin_pow_const = 2.5   # W/m (0.25 mW intraocular into 100 um spot, realistic RLRL range)
    spot_sweep_equal_Hth = []
    for d_um in (25.0, 50.0, 100.0, 250.0, 500.0, 1000.0):
        d_m = d_um * 1e-6
        Phi_d = lin_pow_const * d_m
        E_d = 4.0 * Phi_d / (math.pi * d_m * d_m)
        s = solve_2d_axisymmetric_bioheat(d_m, E_d, refine_factor=4)
        s["r_c_um"] = None; s["z_c_um"] = None; s["T_rpe_radial_K"] = None
        s["Phi_eye_mW"] = Phi_d * 1e3
        s["Phi_per_d_W_m"] = lin_pow_const
        spot_sweep_equal_Hth.append(s)

    # 6d. Pediatric vs Adult 2D Bio-Heat direct test at realistic RLRL (0.60 mW corneal, tau=0.85 -> 0.51 mW intraocular, alpha=5 mrad)
    Phi_rlrl_eye = 0.85 * 0.60e-3
    alpha_rlrl = 0.005  # 5 mrad
    d_adult_rlrl = 0.0170 * alpha_rlrl  # 85 um
    d_ped_rlrl = 0.0145 * alpha_rlrl    # 72.5 um
    E_adult_rlrl = 4.0 * Phi_rlrl_eye / (math.pi * d_adult_rlrl ** 2)
    E_ped_rlrl = 4.0 * Phi_rlrl_eye / (math.pi * d_ped_rlrl ** 2)
    bio_adult_rlrl = solve_2d_axisymmetric_bioheat(d_adult_rlrl, E_adult_rlrl, refine_factor=4)
    bio_ped_rlrl = solve_2d_axisymmetric_bioheat(d_ped_rlrl, E_ped_rlrl, refine_factor=4)
    for b in (bio_adult_rlrl, bio_ped_rlrl):
        b["r_c_um"] = None; b["z_c_um"] = None; b["T_rpe_radial_K"] = None

    max_energy_imbalance = max(
        [g_20["energy_balance_rel_imbalance"], g_40["energy_balance_rel_imbalance"], g_80["energy_balance_rel_imbalance"]]
        + [s["energy_balance_rel_imbalance"] for s in spot_sweep_equal_E]
        + [s["energy_balance_rel_imbalance"] for s in spot_sweep_equal_Hth]
    )

    # 6e. Perfusion sensitivity check at d_ret = 1000 um (honest attribution of axial conduction vs perfusion)
    s_1000_noperf = solve_2d_axisymmetric_bioheat(1000e-6, E_ref, refine_factor=4, w_choroid=0.0)
    perf_effect_1000_pct = 100.0 * abs(s_1000_noperf["T_peak_K"] - T_1000) / T_1000

    checks = {
        "frozen_analytical_ok": amp_abs_err <= tol["frozen_analytical_abs_err_max"],
        "jax_pediatric_amp_ok": jax_chief_rel_err <= tol["jax_pediatric_amp_rel_err_max"],
        "jax_snell_refraction_focus_ok": snell_refraction_focus_ok,
        "box_4d_adversarial_ok": box4d["max_excess"] <= tol["box_4d_adversarial_excess_max"],
        "pennes_rk4_err_ok": ode_res["rk4_max_err_all_grids_K"] <= tol["pennes_rk4_max_err_K_max"],
        "pennes_rk4_order_ok": (
            tol["pennes_rk4_order_ratio_min"] <= ode_res["rk4_ratio_400_800"] <= tol["pennes_rk4_order_ratio_max"]
            and tol["pennes_rk4_order_ratio_min"] <= ode_res["rk4_ratio_800_1600"] <= tol["pennes_rk4_order_ratio_max"]
        ),
        "pennes_scipy_ok": ode_res["scipy_dop853_max_err_K"] <= tol["pennes_scipy_err_K_max"],
        "bioheat_2d_monotone_ok": gci_100["monotone"],
        "bioheat_2d_gci_ok": gci_100["gci_fine_rel"] <= tol["bioheat_2d_gci_fine_rel_max"],
        "bioheat_2d_energy_balance_ok": max_energy_imbalance <= tol["bioheat_2d_energy_balance_rel_max"],
        "bioheat_2d_spot_scaling_ok": spot_ratio_250_25 >= tol["bioheat_2d_spot_scaling_ratio_min"],
    }

    checks = {k: bool(v) for k, v in checks.items()}
    out = {
        "project": "P04",
        "all_checks_passed": all(checks.values()),
        "checks": checks,
        "analytical": {
            "pediatric_amp_exact": amp_calc,
            "pediatric_amp_abs_err": amp_abs_err,
            "pediatric_thermal_amp_exact": fp["f_adult_m"] / fp["f_pediatric_m"],
        },
        "jax_ray_trace": {
            "alpha_10mrad_pediatric": ray_ped,
            "alpha_10mrad_adult": ray_adult,
            "chief_snell_amp_ratio": jax_chief_amp,
            "chief_snell_rel_err": jax_chief_rel_err,
            "finite_pupil_3mm_rms_amp_ratio": jax_finite_rms_amp,
            "finite_pupil_3mm_rel_err": jax_finite_rel_err,
            "finite_pupil_3mm_core_irrad_amp_ratio": jax_core_irrad_amp,
            "finite_pupil_3mm_core_rel_err": jax_core_rel_err,
            "snell_focus_compression_ped": ray_ped["refraction_focus_compression_ratio"],
            "snell_focus_compression_adult": ray_adult["refraction_focus_compression_ratio"],
            "alpha_1p5mrad_chief_snell_amp_ratio": jax_small_chief_amp,
        },
        "box_4d_adversarial": box4d,
        "audits": audits,
        "pennes_ode": ode_res,
        "bioheat_2d": {
            "gci_100um_E1000": gci_100,
            "grid_20x20": {k: v for k, v in g_20.items() if k not in ("r_c_um", "z_c_um", "T_rpe_radial_K")},
            "grid_40x40": {k: v for k, v in g_40.items() if k not in ("r_c_um", "z_c_um", "T_rpe_radial_K")},
            "grid_80x80": {k: v for k, v in g_80.items() if k not in ("r_c_um", "z_c_um", "T_rpe_radial_K")},
            "max_energy_balance_rel_imbalance": max_energy_imbalance,
            "perfusion_1000um_delta_pct": perf_effect_1000_pct,
            "perfusion_baseline_sink_pct": 100.0 * g_80["P_perf_frac"],
            "spot_ratio_250_over_25_equal_E": spot_ratio_250_25,
            "spot_ratio_1000_over_25_equal_E": spot_ratio_1000_25,
            "spot_sweep_equal_E": spot_sweep_equal_E,
            "spot_sweep_equal_Hth": spot_sweep_equal_Hth,
            "rlrl_0p6mW_5mrad_adult": bio_adult_rlrl,
            "rlrl_0p6mW_5mrad_pediatric": bio_ped_rlrl,
            "rlrl_ped_over_adult_dT_ratio": bio_ped_rlrl["T_peak_K"] / bio_adult_rlrl["T_peak_K"],
        },
    }
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/opt/formalgen-optics/workspace/projects/p04/evidence/sandbox_raw.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_passed": out["all_checks_passed"], "checks": checks}, indent=2))
    if not out["all_checks_passed"]:
        sys.exit(2)


if __name__ == "__main__":
    main()
