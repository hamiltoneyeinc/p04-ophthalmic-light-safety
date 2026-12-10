"""Project P04 Study Driver: runs sandboxed multi-physics verification, builds Typst results.json,
and generates publication-ready figures directly from verified sandbox outputs."""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

P04_DIR = Path("/opt/formalgen-optics/workspace/projects/p04")
EV_DIR = P04_DIR / "evidence"
PAPER_DIR = P04_DIR / "paper"
SANDBOX_SH = Path("/opt/formalgen-optics/bin/sandbox-sim.sh")


def fmt(val: float, nd: int = 3) -> str:
    return f"{val:.{nd}f}"


def fmt_sci(val: float, nd: int = 2) -> str:
    return f"{val:.{nd}e}"


def run_sandbox() -> dict:
    EV_DIR.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(SANDBOX_SH),
        "p04-study",
        str(P04_DIR),
        str(EV_DIR),
        "--",
        "/opt/formalgen-optics/.venv/bin/python",
        "/in/p04_sandbox_worker.py",
        "/out/sandbox_raw.json",
    ]
    subprocess.run(cmd, check=True)
    return json.loads((EV_DIR / "sandbox_raw.json").read_text(encoding="utf-8"))


def make_figures(raw: dict) -> None:
    PAPER_DIR.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
        "legend.fontsize": 8,
        "figure.dpi": 220,
    })

    # Figure 1: Pediatric RLRL Hazard Amplification & 4D Worst-Case Sampling Gap
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    rows = raw["audits"]["rlrl_audit"]
    labels = ["0.2 mW\n5 mrad", "0.6 mW\n5 mrad", "1.2 mW\n5 mrad", "0.6 mW\n1.5 mrad", "1.2 mW\n1.5 mrad"]
    x = np.arange(len(labels))
    w = 0.36
    h_adult = [r["adult_17mm"]["H_th_param"] for r in rows]
    h_ped = [r["ped_14p5mm"]["H_th_param"] for r in rows]
    ax1.bar(x - w / 2, h_adult, width=w, color="#2b5c8f", label="Adult (f = 17.0 mm)")
    ax1.bar(x + w / 2, h_ped, width=w, color="#d95f02", label="Pediatric (f = 14.5 mm)")
    ax1.axhline(1.0, color="#b2182b", linestyle="--", linewidth=1.2, label="Parameterized H_th = 1.0")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylabel("Parameterized Thermal Hazard Ratio H_th")
    ax1.set_title("(A) RLRL 650 nm Exposure: Adult vs. Pediatric")
    ax1.grid(axis="y", alpha=0.3)
    ax1.legend(loc="upper left", frameon=True)

    # Panel B: 50,000 Halton samples vs Lean Proved Worst-Case Corner & Scan-Stall Jump
    box = raw["box_4d_adversarial"]
    cats = ["Thermal H_th\n(4D Box)", "Photochemical H_ph\n(4D Box)"]
    halton_frac = [100.0 * box["H_th_max_sample"] / box["H_th_corner"], 100.0 * box["H_ph_max_sample"] / box["H_ph_corner"]]
    corner_frac = [100.0 * box["H_th_max_opt"] / box["H_th_corner"], 100.0 * box["H_ph_max_opt"] / box["H_ph_corner"]]
    xb = np.arange(len(cats))
    b1 = ax2.bar(xb - 0.18, halton_frac, width=0.34, color="#7570b3", label="Best of 50,000 Halton samples")
    b2 = ax2.bar(xb + 0.18, corner_frac, width=0.34, color="#1b9e77", label="Lean Proved Corner / L-BFGS-B")
    ax2.axhline(100.0, color="#333333", linestyle=":", linewidth=1.0)
    for bar in list(b1) + list(b2):
        h = bar.get_height()
        ax2.text(bar.get_x() + bar.get_width() / 2, h + 1.5, f"{h:.1f}%", ha="center", va="bottom", fontsize=8)
    ax2.set_ylim(0, 118)
    ax2.set_xticks(xb)
    ax2.set_xticklabels(cats)
    ax2.set_ylabel("% of True Continuous-Box Supremum")
    ax2.set_title("(B) Sampling Blind Spot vs. Whole-Box Proof")
    ax2.grid(axis="y", alpha=0.3)
    ax2.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(PAPER_DIR / "fig1_p04_box_and_rlrl.png", bbox_inches="tight")
    plt.close(fig)

    # Figure 2: 2D Axisymmetric RPE-Choroid Bio-Heat Spot-Size Physics & 3-Grid Convergence
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    eq_e = raw["bioheat_2d"]["spot_sweep_equal_E"]
    eq_h = raw["bioheat_2d"]["spot_sweep_equal_Hth"]
    ds = [s["d_ret_um"] for s in eq_e]
    t_e = [s["T_peak_K"] for s in eq_e]
    t_cj = [s["T_carslaw_inf_K"] for s in eq_e]
    t_h = [s["T_peak_K"] for s in eq_h]

    ax1.loglog(ds, t_e, "o-", color="#2b5c8f", linewidth=1.8, markersize=5, label="2D FV PDE (Equal E_ret = 1000 W/m²)")
    ax1.loglog(ds, t_cj, "--", color="#777777", linewidth=1.2, label="Carslaw-Jaeger 2-sided disk (q d / 4k)")
    ax1.set_xlabel("Retinal Spot Diameter d_ret (µm)")
    ax1.set_ylabel("Steady-State Peak RPE ΔT_peak (K)")
    ax1.set_title("(A) Lateral-Conduction Origin of C_E Scaling")
    ax1.grid(True, which="both", alpha=0.28)
    ax1.legend(loc="upper left", frameon=True)

    # Panel B: Equal-(Phi/d_ret) Invariance + 3-grid convergence inset (dynamically computed from raw sweep!)
    t_h_25_250 = [s["T_peak_K"] for s in eq_h if s["d_ret_um"] <= 251.0]
    t_h_mean = float(np.mean(t_h_25_250))
    t_h_dev_pct = 100.0 * max(abs(v - t_h_mean) for v in t_h_25_250) / t_h_mean
    ax2.semilogx(ds, t_h, "s-", color="#d95f02", linewidth=1.8, markersize=5, label="Equal Φ_eye / d_ret = 2.5 W/m (H_th const)")
    ax2.axhline(t_h_mean, color="#1b9e77", linestyle="--", linewidth=1.1, label=f"25–250 µm Mean ({t_h_mean:.3f} K, ±{t_h_dev_pct:.1f}%)")
    ax2.set_xlabel("Retinal Spot Diameter d_ret (µm)")
    ax2.set_ylabel("Steady-State Peak RPE ΔT_peak (K)")
    ax2.set_ylim(0.0, 0.78)
    ax2.set_title("(B) Diameter-Cooled Thermal Ratio Invariance")
    ax2.grid(True, which="both", alpha=0.28)
    ax2.legend(loc="lower left", frameon=True)

    # Inset showing 3-grid convergence (h^2 vs T_peak)
    gci = raw["bioheat_2d"]["gci_100um_E1000"]
    inset = ax2.inset_axes([0.52, 0.56, 0.44, 0.38])
    h_vals = np.array([1.0, 0.5, 0.25, 0.0])
    t_vals = np.array([gci["f3_coarse"], gci["f2_mid"], gci["f1_fine"], gci["f_extrapolated"]]) * 1e3
    inset.plot(h_vals[:3] ** 2, t_vals[:3], "o-", color="#2b5c8f", markersize=4, linewidth=1.2)
    inset.plot([0.0], [t_vals[3]], "*", color="#b2182b", markersize=7, label="Rich. ext.")
    inset.set_title(f"3-Grid GCI={gci['gci_fine_rel']*100:.2f}%, p={gci['p_observed']:.2f}", fontsize=7)
    inset.set_xlabel("(h / h_coarse)²", fontsize=7)
    inset.set_ylabel("ΔT (mK)", fontsize=7)
    inset.tick_params(labelsize=6.5)
    inset.grid(alpha=0.3)

    fig.tight_layout()
    fig.savefig(PAPER_DIR / "fig2_p04_2d_bioheat_gci.png", bbox_inches="tight")
    plt.close(fig)


def build_results_json(raw: dict) -> dict:
    fg_s = json.loads((P04_DIR / "formalgen_static/driver_summary.json").read_text(encoding="utf-8"))
    fg_d = json.loads((P04_DIR / "formalgen_dyn/driver_summary.json").read_text(encoding="utf-8"))
    lean_audit = json.loads((EV_DIR / "lean_audit.json").read_text(encoding="utf-8"))

    box = raw["box_4d_adversarial"]
    ray = raw["jax_ray_trace"]
    ode = raw["pennes_ode"]
    bio = raw["bioheat_2d"]
    gci = bio["gci_100um_E1000"]
    rlrl = raw["audits"]["rlrl_audit"]
    stall = raw["audits"]["scan_stall_audit"]
    eq_e = bio["spot_sweep_equal_E"]
    eq_h = bio["spot_sweep_equal_Hth"]

    th_sample_gap_pct = 100.0 * (1.0 - box["H_th_max_sample"] / box["H_th_corner"])
    ph_sample_gap_pct = 100.0 * (1.0 - box["H_ph_max_sample"] / box["H_ph_corner"])

    eq_h_25_250 = [s["T_peak_K"] for s in eq_h if s["d_ret_um"] <= 251.0]
    eq_h_mean = float(np.mean(eq_h_25_250))
    eq_h_max_dev_pct = 100.0 * max(abs(v - eq_h_mean) for v in eq_h_25_250) / eq_h_mean
    eq_h_irrad_span_25_250 = eq_h[0]["E_ret_W_m2"] / eq_h[3]["E_ret_W_m2"]

    results = {
        "project": "P04",
        "vendor_commit_short": fg_s["vendor_commit"][:8],
        "fg_static_theorems": str(fg_s["num_theorems"]),
        "fg_static_axioms_audited": str(fg_s["num_axioms_audited"]),
        "fg_static_sha_short": fg_s["certificate_sha256"][:12],
        "fg_dyn_theorems": str(fg_d["num_theorems"]),
        "fg_dyn_axioms_audited": str(fg_d["num_axioms_audited"]),
        "fg_dyn_sha_short": fg_d["certificate_sha256"][:12],
        "wave2_light_theorems": str(lean_audit["wave2_light_count"]),
        "bridge_p04_theorems": str(lean_audit["p04_bridge_count"]),
        "total_custom_theorems": str(lean_audit["total_audited_count"]),
        # Analytical & Ray Trace
        "ped_amp_exact": fmt(raw["analytical"]["pediatric_amp_exact"], 4),
        "ped_amp_pct": fmt((raw["analytical"]["pediatric_amp_exact"] - 1.0) * 100.0, 1),
        "ped_th_amp_exact": fmt(raw["analytical"]["pediatric_thermal_amp_exact"], 4),
        "ped_th_amp_pct": fmt((raw["analytical"]["pediatric_thermal_amp_exact"] - 1.0) * 100.0, 1),
        "jax_chief_amp": fmt(ray["chief_snell_amp_ratio"], 6),
        "jax_chief_rel_err": fmt_sci(ray["chief_snell_rel_err"], 2),
        "jax_finite_rms_amp": fmt(ray["finite_pupil_3mm_rms_amp_ratio"], 4),
        "jax_finite_softening_pct": fmt(ray["finite_pupil_3mm_rel_err"] * 100.0, 2),
        "jax_core_irrad_amp": fmt(ray["finite_pupil_3mm_core_irrad_amp_ratio"], 4),
        "jax_snell_focus_comp_ped": f"{ray['snell_focus_compression_ped']:.0f}",
        "jax_snell_focus_comp_adult": f"{ray['snell_focus_compression_adult']:.0f}",
        "jax_n_rays": f"{ray['alpha_10mrad_pediatric']['n_rays_traced']:,}",
        # 4D Box Adversarial
        "box_halton_n": f"{box['n_halton_samples']:,}",
        "box_lbfgs_n": str(box["n_lbfgs_starts"]),
        "box_Hth_corner": fmt(box["H_th_corner"], 3),
        "box_Hth_halton": fmt(box["H_th_max_sample"], 3),
        "box_Hth_gap_pct": fmt(th_sample_gap_pct, 1),
        "box_Hph_corner": fmt(box["H_ph_corner"], 3),
        "box_Hph_halton": fmt(box["H_ph_max_sample"], 3),
        "box_Hph_gap_pct": fmt(ph_sample_gap_pct, 1),
        "box_max_excess": fmt_sci(box["max_excess"], 2),
        # RLRL audit key values
        "rlrl_Kth_ref": fmt(raw["audits"]["parameterized_K_th_ref_W_m"], 1),
        "rlrl_Q_ref_J_cm2": f"{raw['audits']['parameterized_Q_ref_J_m2'] * 1e-4:.0f}",
        "rlrl_0p2_5_adult_Hth": fmt(rlrl[0]["adult_17mm"]["H_th_param"], 2),
        "rlrl_0p2_5_ped_Hth": fmt(rlrl[0]["ped_14p5mm"]["H_th_param"], 2),
        "rlrl_0p6_5_adult_Hth": fmt(rlrl[1]["adult_17mm"]["H_th_param"], 2),
        "rlrl_0p6_5_ped_Hth": fmt(rlrl[1]["ped_14p5mm"]["H_th_param"], 2),
        "rlrl_0p6_5_adult_E": fmt(rlrl[1]["adult_17mm"]["E_ret_mW_cm2"], 0),
        "rlrl_0p6_5_ped_E": fmt(rlrl[1]["ped_14p5mm"]["E_ret_mW_cm2"], 0),
        "rlrl_1p2_5_adult_Hth": fmt(rlrl[2]["adult_17mm"]["H_th_param"], 2),
        "rlrl_1p2_5_ped_Hth": fmt(rlrl[2]["ped_14p5mm"]["H_th_param"], 2),
        "rlrl_0p6_1p5_adult_Hth": fmt(rlrl[3]["adult_17mm"]["H_th_param"], 2),
        "rlrl_0p6_1p5_ped_Hth": fmt(rlrl[3]["ped_14p5mm"]["H_th_param"], 2),
        "rlrl_1p2_1p5_adult_Hth": fmt(rlrl[4]["adult_17mm"]["H_th_param"], 2),
        "rlrl_1p2_1p5_ped_Hth": fmt(rlrl[4]["ped_14p5mm"]["H_th_param"], 2),
        # Scan stall
        "stall_20_th": fmt(stall[0]["thermal_jump_factor"], 2),
        "stall_20_ph": fmt(stall[0]["photochemical_jump_factor"], 1),
        "stall_50_th": fmt(stall[1]["thermal_jump_factor"], 2),
        "stall_50_ph": fmt(stall[1]["photochemical_jump_factor"], 1),
        "stall_100_th": fmt(stall[2]["thermal_jump_factor"], 2),
        "stall_100_ph": fmt(stall[2]["photochemical_jump_factor"], 1),
        # Pennes ODE
        "ode_rk4_400_err": fmt_sci(ode["rk4_err_N400_K"], 2),
        "ode_rk4_1600_err": fmt_sci(ode["rk4_err_N1600_K"], 2),
        "ode_rk4_max_all_err": fmt_sci(ode["rk4_max_err_all_grids_K"], 2),
        "ode_rk4_ratio": fmt(ode["rk4_ratio_800_1600"], 2),
        "ode_scipy_err": fmt_sci(ode["scipy_dop853_max_err_K"], 2),
        # 2D Bio-Heat GCI & Spot Scaling
        "bio_f3_mK": fmt(gci["f3_coarse"] * 1e3, 3),
        "bio_f2_mK": fmt(gci["f2_mid"] * 1e3, 3),
        "bio_f1_mK": fmt(gci["f1_fine"] * 1e3, 3),
        "bio_fext_mK": fmt(gci["f_extrapolated"] * 1e3, 3),
        "bio_p_obs": fmt(gci["p_observed"], 3),
        "bio_gci_fine_pct": fmt(gci["gci_fine_rel"] * 100.0, 3),
        "bio_gci_mid_pct": fmt(gci["gci_mid_rel"] * 100.0, 3),
        "bio_asym_ratio": fmt(gci["asymptotic_ratio"], 4),
        "bio_energy_imb": fmt_sci(bio["max_energy_balance_rel_imbalance"], 2),
        "bio_perf_sink_pct": fmt(bio["perfusion_baseline_sink_pct"], 2),
        "bio_perf_1000_delta_pct": fmt(bio["perfusion_1000um_delta_pct"], 3),
        "bio_T_25_mK": fmt(eq_e[0]["T_peak_K"] * 1e3, 2),
        "bio_T_100_mK": fmt(eq_e[2]["T_peak_K"] * 1e3, 2),
        "bio_T_250_mK": fmt(eq_e[3]["T_peak_K"] * 1e3, 2),
        "bio_T_1000_mK": fmt(eq_e[5]["T_peak_K"] * 1e3, 2),
        "bio_ratio_250_25": fmt(bio["spot_ratio_250_over_25_equal_E"], 2),
        "bio_ratio_1000_25": fmt(bio["spot_ratio_1000_over_25_equal_E"], 2),
        "bio_eqH_irrad_span": fmt(eq_h_irrad_span_25_250, 0),
        "bio_eqH_mean_K": fmt(eq_h_mean, 3),
        "bio_eqH_dev_pct": fmt(eq_h_max_dev_pct, 1),
        "bio_eqH_25_K": fmt(eq_h[0]["T_peak_K"], 3),
        "bio_eqH_100_K": fmt(eq_h[2]["T_peak_K"], 3),
        "bio_eqH_250_K": fmt(eq_h[3]["T_peak_K"], 3),
        "bio_eqH_1000_K": fmt(eq_h[5]["T_peak_K"], 3),
        "bio_rlrl_adult_K": fmt(bio["rlrl_0p6mW_5mrad_adult"]["T_peak_K"], 3),
        "bio_rlrl_ped_K": fmt(bio["rlrl_0p6mW_5mrad_pediatric"]["T_peak_K"], 3),
        "bio_rlrl_ped_ratio": fmt(bio["rlrl_ped_over_adult_dT_ratio"], 4),
    }
    (EV_DIR / "results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    return results


def main() -> None:
    raw = run_sandbox()
    assert raw["all_checks_passed"] is True, raw["checks"]
    make_figures(raw)
    res = build_results_json(raw)
    print(json.dumps({"status": "P04_STUDY_COMPLETE", "gci_fine_pct": res["bio_gci_fine_pct"], "ped_amp": res["ped_amp_exact"]}, indent=2))


if __name__ == "__main__":
    main()
