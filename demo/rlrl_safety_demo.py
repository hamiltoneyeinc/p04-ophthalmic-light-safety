#!/usr/bin/env python3
"""Public Open Demo — P04 Whole-Box Pediatric Ophthalmic Light-Safety Checker (Toy Single-Band Demo).

Demonstrates the verified worst-case 4D corner theorem and scan-stall fault amplification on a
single parameterized CW red-light (650 nm) example. Does NOT include multi-standard licensed
spectral weighting tables, pulsed train integrators, or OEM compliance compilers (which reside
in the commercial dual-licensed engine).

Note: Parameterized reference ceilings are illustrative only and are NOT a substitute for
licensed ISO 15004-2 / ANSI Z80.36 radiometric compliance testing.
"""
from __future__ import annotations

import argparse
import json
import math


def evaluate_worst_case_box(
    phi0_lo_mW: float,
    phi0_hi_mW: float,
    f_lo_mm: float,
    f_hi_mm: float,
    alpha_lo_mrad: float,
    alpha_hi_mrad: float,
    t_lo_s: float,
    t_hi_s: float,
    tau_oc: float = 0.85,
    k_th_ref_W_m: float = 15.0,
    q_ref_J_m2: float = 1.0e7,
) -> dict:
    for v in (phi0_lo_mW, phi0_hi_mW, f_lo_mm, f_hi_mm, alpha_lo_mrad, alpha_hi_mrad, t_lo_s, t_hi_s, tau_oc, k_th_ref_W_m, q_ref_J_m2):
        if not math.isfinite(v) or v <= 0.0:
            raise ValueError(f"All optical parameters and reference ceilings must be strictly positive and finite; got {v}")
    assert phi0_lo_mW <= phi0_hi_mW
    assert f_lo_mm <= f_hi_mm
    assert alpha_lo_mrad <= alpha_hi_mrad
    assert t_lo_s <= t_hi_s
    assert tau_oc <= 1.0

    # By OptoFormalWave2.whole_box_thermal_safety_iff and whole_box_photochemical_safety_iff,
    # the supremum over the entire continuous 4D box is attained at (Phi_hi, f_lo, alpha_lo, t_hi).
    phi_eye_W = tau_oc * phi0_hi_mW * 1e-3
    f_lo_m = f_lo_mm * 1e-3
    f_hi_m = f_hi_mm * 1e-3
    alpha_lo_rad = alpha_lo_mrad * 1e-3
    d_ret_min_m = f_lo_m * alpha_lo_rad
    e_ret_max = 4.0 * phi_eye_W / (math.pi * d_ret_min_m ** 2)
    q_ret_max = e_ret_max * t_hi_s
    h_th_worst = (phi_eye_W / d_ret_min_m) / k_th_ref_W_m
    h_ph_worst = q_ret_max / q_ref_J_m2

    return {
        "worst_case_corner": {
            "phi0_hi_mW": phi0_hi_mW,
            "f_lo_mm": f_lo_mm,
            "alpha_lo_mrad": alpha_lo_mrad,
            "t_hi_s": t_hi_s,
        },
        "d_ret_min_um": d_ret_min_m * 1e6,
        "E_ret_max_W_m2": e_ret_max,
        "Q_ret_max_J_cm2": q_ret_max * 1e-4,
        "H_th_worst_param": h_th_worst,
        "H_ph_worst_param": h_ph_worst,
        "pediatric_vs_max_f_irradiance_amp": (f_hi_m / f_lo_m) ** 2,
        "scan_stall_thermal_jump": alpha_hi_mrad / alpha_lo_mrad,
        "scan_stall_photo_jump": (alpha_hi_mrad / alpha_lo_mrad) ** 2,
        "whole_box_safe_under_param_limits": bool(h_th_worst <= 1.0 and h_ph_worst <= 1.0),
    }


def main() -> None:
    p = argparse.ArgumentParser(description="P04 Open Whole-Box Ophthalmic Light-Safety Toy Demo")
    p.add_argument("--phi-lo", type=float, default=0.20, help="Min corneal power (mW)")
    p.add_argument("--phi-hi", type=float, default=0.60, help="Max corneal power (mW)")
    p.add_argument("--f-lo", type=float, default=14.5, help="Min ocular focal length (mm)")
    p.add_argument("--f-hi", type=float, default=17.0, help="Max ocular focal length (mm)")
    p.add_argument("--alpha-lo", type=float, default=1.5, help="Min angular subtense (mrad)")
    p.add_argument("--alpha-hi", type=float, default=5.0, help="Max angular subtense (mrad)")
    p.add_argument("--t-lo", type=float, default=60.0, help="Min duration (s)")
    p.add_argument("--t-hi", type=float, default=180.0, help="Max duration (s)")
    args = p.parse_args()
    print(json.dumps(evaluate_worst_case_box(
        args.phi_lo, args.phi_hi, args.f_lo, args.f_hi, args.alpha_lo, args.alpha_hi, args.t_lo, args.t_hi
    ), indent=2))


if __name__ == "__main__":
    main()
