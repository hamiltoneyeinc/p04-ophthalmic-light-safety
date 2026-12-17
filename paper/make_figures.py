#!/usr/bin/env python3
"""Generate the two figures of paper/paper.typ as pure vector PDFs (pass --png for 300-DPI PNG copies).

Run from the repository root: python3 paper/make_figures.py

Both figures plot values from evidence/results.json or closed-form values that must reproduce it.
check_receipts() first recomputes the amplification factors, the red-light scenarios, the box corners, the
50,000-point Halton maxima, the spot-collapse factors, and the mesh convergence indices. It also checks that
the two bio-heat sweeps are rescalings of each other and that every stored gate holds. The run stops on any
disagreement. The ray trace, the optimizer, the ODE integrators, and the heat solver are not rerun. Figures
are drawn at their placed width, so font sizes print at true size.
"""
import itertools
import json
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib.ticker import NullLocator

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"


def load(name):
    return json.loads((ROOT / "evidence" / name).read_text(encoding="utf-8"))


results = load("results.json")
expected = load("expected.json")
receipt = load("receipt.json")

WIDTH = 6.80  # placed width in inches (letter page, 0.85 in side margins)

# Study inputs, as set in sim/p04_sandbox_worker.py (SI units unless the name says otherwise)
F_SHORT = expected["frozen_parameters"]["f_pediatric_m"]
F_ADULT = expected["frozen_parameters"]["f_adult_m"]
K_TISSUE = expected["frozen_parameters"]["k_tissue_W_mK"]
ABSORBED = expected["frozen_parameters"]["rpe_absorption_frac"]
TAU_OC = 0.85
K_TH = 15.0  # illustrative thermal ceiling (W/m)
Q_LIM = 1.0e7  # illustrative photochemical ceiling (J/m^2)
E_SWEEP = 1000.0  # irradiance of the fixed-irradiance sweep (W/m^2)
PHI_PER_D = 2.5  # power-to-diameter ratio of the fixed-ratio sweep (W/m)
SCENARIOS = (  # receipt tag, corneal power (mW), subtense (mrad)
    ("0p2_5", 0.20, 5.0),
    ("0p6_5", 0.60, 5.0),
    ("1p2_5", 1.20, 5.0),
    ("0p6_1p5", 0.60, 1.5),
    ("1p2_1p5", 1.20, 1.5),
)
EYES = (("adult", F_ADULT), ("ped", F_SHORT))
BOX = {  # operating box of the sampling study
    "phi": (0.05e-3, 1.2e-3),
    "f": (0.0145, 0.0190),
    "alpha": (0.0015, 0.100),
    "t": (10.0, 180.0),
    "w": (1.0, 4.0),
}
N_HALTON = 50_000
DIAMETERS_E = (25, 100, 250, 1000)  # stored spot diameters at fixed irradiance (µm)
DIAMETERS_H = (25, 50, 100, 250, 1000)  # stored spot diameters at fixed power-to-diameter ratio (µm)

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
GREEN = "#009E73"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"
SKY = "#56B4E9"
MARK = dict(linewidth=1.5, markeredgecolor=BLACK, markeredgewidth=0.4)
BAR = dict(edgecolor=BLACK, linewidth=0.5, zorder=3)
MASK = dict(facecolor="white", edgecolor="none", pad=1.0)
LEGEND = dict(frameon=True, facecolor="white", edgecolor="none", framealpha=1.0, fancybox=False, handlelength=1.6,
              handletextpad=0.5, labelspacing=0.3, borderpad=0.2, borderaxespad=0.2)

# Stop if Liberation Sans is missing instead of silently substituting another font.
font_manager.findfont("Liberation Sans", fallback_to_default=False)
plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "Liberation Sans",
    "mathtext.cal": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 6,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition, message):
    if not condition:
        raise ValueError(f"Receipt check failed: {message}")


def stored(key):
    """Numeric value of a receipt, which is stored as a rounded string."""
    return float(results[key].replace(",", ""))


def rounding_interval(key):
    """Smallest and largest values that round to the stored decimal string."""
    text = results[key]
    digits = len(text.split(".")[1]) if "." in text else 0
    half = 0.5 * 10.0**-digits
    return float(text) - half, float(text) + half


def require_consistent(key, formula, inputs):
    """Require that a stored value can follow from stored inputs, given the rounding of all of them.

    Every formula used here is monotone in each input on these narrow intervals, so its extremes lie at
    interval endpoints.
    """
    values = [formula(*corner) for corner in itertools.product(*map(rounding_interval, inputs))]
    low, high = rounding_interval(key)
    require(max(values) >= low and min(values) <= high,
            f"{key}: computed {min(values):.6g} to {max(values):.6g}, stored {results[key]}")


def thermal_ratio(phi_eye, f_eye, alpha, weight):
    return phi_eye * weight / (K_TH * f_eye * alpha)


def irradiance(phi_eye, f_eye, alpha):
    return 4.0 * phi_eye / (math.pi * (f_eye * alpha) ** 2)


def photochemical_ratio(phi_eye, f_eye, alpha, duration):
    return irradiance(phi_eye, f_eye, alpha) * duration / Q_LIM


def scenario_ratio(power_mw, alpha_mrad, f_eye):
    return thermal_ratio(TAU_OC * power_mw * 1e-3, f_eye, alpha_mrad * 1e-3, 1.0)


def disk_law(flux, diameter_um):
    """Center temperature rise (K) of a thin disk source in an infinite medium."""
    return flux * diameter_um * 1e-6 / (4.0 * K_TISSUE)


def fixed_ratio_irradiance(diameter_um):
    return 4.0 * PHI_PER_D / (math.pi * diameter_um * 1e-6)


def radical_inverse(count, base):
    """Halton coordinates of indices 1 to count in one prime base."""
    index = np.arange(1, count + 1)
    values = np.zeros(count)
    scale = 1.0
    while index.any():
        scale /= base
        values += scale * (index % base)
        index //= base
    return values


def check_amplification():
    amp = (F_ADULT / F_SHORT) ** 2
    frozen = expected["frozen_parameters"]["pediatric_amp_exact"]
    tolerance = expected["tolerances"]["frozen_analytical_abs_err_max"]
    require(abs(amp - frozen) <= tolerance, "frozen amplification factor")
    require_consistent("jax_finite_softening_pct", lambda rms: 100.0 * (1.0 - rms / amp), ["jax_finite_rms_amp"])
    # The 17 x 17 grids of pupil points and of field angles each keep the nodes inside the inscribed circle.
    nodes = sum(i * i + j * j <= 64 for i in range(-8, 9) for j in range(-8, 9))
    return {
        "ped_amp_exact": f"{amp:.4f}",
        "ped_amp_pct": f"{100.0 * (amp - 1.0):.1f}",
        "ped_th_amp_exact": f"{F_ADULT / F_SHORT:.4f}",
        "ped_th_amp_pct": f"{100.0 * (F_ADULT / F_SHORT - 1.0):.1f}",
        "jax_chief_amp": f"{amp:.6f}",
        "jax_n_rays": f"{nodes * nodes:,}",
    }


def check_exposures():
    texts = {"rlrl_Kth_ref": f"{K_TH:.1f}", "rlrl_Q_ref_J_cm2": f"{Q_LIM * 1e-4:.0f}"}
    for eye, f_eye in EYES:
        for tag, power, alpha in SCENARIOS:
            texts[f"rlrl_{tag}_{eye}_Hth"] = f"{scenario_ratio(power, alpha, f_eye):.2f}"
        texts[f"rlrl_0p6_5_{eye}_E"] = f"{0.1 * irradiance(TAU_OC * 0.60e-3, f_eye, 5.0e-3):.0f}"  # mW/cm^2
    for alpha in (20, 50, 100):
        factor = alpha / 1.5
        texts[f"stall_{alpha}_th"] = f"{factor:.2f}"
        texts[f"stall_{alpha}_ph"] = f"{factor**2:.1f}"
    return texts


def check_box():
    """Recompute both corners and the largest ratio among the 50,000 Halton points."""
    unit = [radical_inverse(N_HALTON, base) for base in (2, 3, 5, 7)]

    def sample(name, axis):
        low, high = BOX[name]
        return low + unit[axis] * (high - low)

    phi, f_eye, alpha = sample("phi", 0), sample("f", 1), sample("alpha", 2)
    corner = (BOX["phi"][1], BOX["f"][0], BOX["alpha"][0])
    texts = {"box_halton_n": f"{N_HALTON:,}"}
    # The thermal weight and the duration share the fourth Halton coordinate, as in the study.
    for tag, ratio, last in (("Hth", thermal_ratio, "w"), ("Hph", photochemical_ratio, "t")):
        top = ratio(*corner, BOX[last][1])
        best = float(np.max(ratio(phi, f_eye, alpha, sample(last, 3))))
        texts[f"box_{tag}_corner"] = f"{top:.3f}"
        texts[f"box_{tag}_halton"] = f"{best:.3f}"
        texts[f"box_{tag}_gap_pct"] = f"{100.0 * (1.0 - best / top):.1f}"
    return texts


def check_bioheat():
    """Check the convergence indices and the sweeps within the rounding of the stored temperatures."""
    grids = ["bio_f3_mK", "bio_f2_mK", "bio_f1_mK"]
    coarse, middle, fine = map(stored, grids)
    require(coarse > middle > fine and coarse - middle > middle - fine, "monotone three-grid convergence")
    # With a grid ratio of 2, the factor 2^p of the observed order p equals the ratio of successive changes.
    require_consistent("bio_p_obs", lambda a, b, c: math.log2((a - b) / (b - c)), grids)
    require_consistent("bio_fext_mK", lambda a, b, c: c - (b - c) / ((a - b) / (b - c) - 1.0), grids)
    require_consistent("bio_gci_fine_pct", lambda a, b, c: 125.0 * (b - c) / c / ((a - b) / (b - c) - 1.0), grids)
    require_consistent("bio_gci_mid_pct", lambda a, b, c: 125.0 * (a - b) / b / ((a - b) / (b - c) - 1.0), grids)
    require_consistent("bio_asym_ratio", lambda b, c: c / b, grids[1:])

    require_consistent("bio_T_100_mK", lambda c: c, ["bio_f1_mK"])
    require_consistent("bio_ratio_250_25", lambda a, b: a / b, ["bio_T_250_mK", "bio_T_25_mK"])
    require_consistent("bio_ratio_1000_25", lambda a, b: a / b, ["bio_T_1000_mK", "bio_T_25_mK"])
    require_consistent("bio_rlrl_ped_ratio", lambda a, b: a / b, ["bio_rlrl_ped_K", "bio_rlrl_adult_K"])
    # The heat equation is linear, so the fixed-ratio sweep rescales the fixed-irradiance sweep.
    for diameter in DIAMETERS_E:
        scale = 1e-3 * fixed_ratio_irradiance(diameter) / E_SWEEP
        require_consistent(f"bio_eqH_{diameter}_K", lambda rise, scale=scale: rise * scale, [f"bio_T_{diameter}_mK"])
    small = [f"bio_eqH_{diameter}_K" for diameter in DIAMETERS_H if diameter <= 250]
    require_consistent("bio_eqH_mean_K", lambda *rises: np.mean(rises), small)
    require_consistent("bio_eqH_dev_pct",
                       lambda *rises: 100.0 * np.max(np.abs(np.divide(rises, np.mean(rises)) - 1.0)), small)
    return {"bio_eqH_irrad_span": f"{fixed_ratio_irradiance(25) / fixed_ratio_irradiance(250):.0f}"}


def check_gates():
    limits = expected["tolerances"]
    require(receipt["all_passed"] and all(check["passed"] for check in receipt["checks"]), "all stored gates passed")
    require(set(results) - set(receipt["metrics"]) == {"bio_eqH_50_K"}, "keys shared with the replay receipt")
    for key, text in receipt["metrics"].items():
        require(results[key] == text, f"{key}: results {results[key]}, replay receipt {text}")
    for key, limit in (
        ("jax_chief_rel_err", limits["jax_pediatric_amp_rel_err_max"]),
        ("box_max_excess", limits["box_4d_adversarial_excess_max"]),
        ("ode_rk4_max_all_err", limits["pennes_rk4_max_err_K_max"]),
        ("ode_scipy_err", limits["pennes_scipy_err_K_max"]),
        ("bio_gci_fine_pct", 100.0 * limits["bioheat_2d_gci_fine_rel_max"]),
        ("bio_energy_imb", limits["bioheat_2d_energy_balance_rel_max"]),
    ):
        require(stored(key) <= limit, f"{key} within its gate")
    order_low, order_high = limits["pennes_rk4_order_ratio_min"], limits["pennes_rk4_order_ratio_max"]
    require(order_low <= stored("ode_rk4_ratio") <= order_high, "fourth-order error ratio")
    require(stored("bio_ratio_250_25") >= limits["bioheat_2d_spot_scaling_ratio_min"], "spot-scaling ratio")


def check_receipts():
    """Stop unless the study inputs and stored values reproduce the headline receipts."""
    texts = {**check_amplification(), **check_exposures(), **check_box(), **check_bioheat()}
    for key, text in texts.items():
        require(text == results[key], f"{key}: computed {text}, stored {results[key]}")
    check_gates()
    print(f"Receipts agree: {len(texts)} values recomputed exactly; bio-heat values agree within rounding")


def add_axes_inches(fig, left, bottom, width, height):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax, axis="both"):
    ax.grid(axis=axis, linestyle="--", linewidth=0.5, color=GRID, alpha=0.3)


def log_diameter_axis(ax):
    """Logarithmic spot-diameter axis with plain tick labels, which need no mathtext glyphs."""
    ax.set_xscale("log")
    ax.set_xlim(19, 1320)
    ax.set_xticks(DIAMETERS_E, [str(diameter) for diameter in DIAMETERS_E])
    ax.xaxis.set_minor_locator(NullLocator())
    ax.set_xlabel("Spot diameter (µm)")


def save(fig, name, write_png=False):
    """Write the vector PDF embedded in the paper (and optionally a 300-DPI PNG)."""
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    if write_png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {pdf_path.relative_to(ROOT)} and {png_path.relative_to(ROOT)}")
    else:
        print(f"Generated {pdf_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_exposure_box():
    fig = plt.figure(figsize=(WIDTH, 2.95))

    # (a) Thermal ratio of the five red-light scenarios in both eyes
    ax = add_axes_inches(fig, 0.50, 0.52, 3.35, 2.08)
    for (_, f_eye), shift, color, label in zip(EYES, (-0.19, 0.19), (BLUE, ORANGE),
                                                ("Adult eye, 17.0 mm", "Short eye, 14.5 mm")):
        heights = [scenario_ratio(power, alpha, f_eye) for _, power, alpha in SCENARIOS]
        ax.bar([x + shift for x in range(len(SCENARIOS))], heights, width=0.38, color=color, label=label, **BAR)
    ax.axhline(1.0, linestyle="--", linewidth=1.0, color=BLACK, zorder=4)
    ax.text(-0.42, 1.09, "Illustrative ceiling", ha="left", va="bottom", bbox=MASK, zorder=2.5)
    ax.set_xlim(-0.5, 4.5)
    ax.set_xticks(range(len(SCENARIOS)), [f"{power:.2f} mW\n{alpha:.1f} mrad" for _, power, alpha in SCENARIOS])
    ax.set_ylim(0, 3.5)
    ax.set_yticks([0, 1, 2, 3])
    ax.set_ylabel(r"Thermal ratio $H_\mathrm{th}$")
    ax.set_title("(a) Red-light scenarios, 650 nm, 180 s")
    add_grid(ax, "y")
    ax.legend(loc="upper left", **LEGEND)

    # (b) Largest sampled ratio as a share of the corner value
    ax = add_axes_inches(fig, 4.50, 0.52, 2.20, 2.08)
    sampled = [100.0 * stored(f"box_{tag}_halton") / stored(f"box_{tag}_corner") for tag in ("Hth", "Hph")]
    for heights, shift, color, label in ((sampled, -0.19, SKY, "Best of 50,000 samples"),
                                         ([100.0, 100.0], 0.19, GREEN, "Proved worst-case corner")):
        ax.bar([x + shift for x in range(2)], heights, width=0.38, color=color, label=label, **BAR)
        for x, height in enumerate(heights):
            ax.text(x + shift, height + 2.5, f"{height:.1f}%", ha="center", va="bottom", bbox=MASK, zorder=2.5)
    ax.set_xlim(-0.5, 1.5)
    ax.set_xticks(range(2), ["Thermal\n" + r"$H_\mathrm{th}$", "Photochemical\n" + r"$H_\mathrm{ph}$"])
    ax.set_ylim(0, 155)
    ax.set_yticks([0, 25, 50, 75, 100])
    ax.set_ylabel("Share of corner value (%)")
    ax.set_title("(b) Sampling blind spot")
    add_grid(ax, "y")
    ax.legend(loc="upper left", **LEGEND)
    save(fig, "fig1_exposure_box", write_png="--png" in sys.argv)


def fig2_bioheat():
    fig = plt.figure(figsize=(WIDTH, 2.75))
    bottom, width, height = 0.48, 1.62, 1.95

    # (a) Fixed irradiance: heating grows with spot size and falls below the infinite-medium disk law
    ax = add_axes_inches(fig, 0.52, bottom, width, height)
    ax.plot(DIAMETERS_E, [stored(f"bio_T_{diameter}_mK") for diameter in DIAMETERS_E], color=BLUE, marker="o",
            markersize=4.2, label="2D solver", zorder=4, **MARK)
    ax.plot(DIAMETERS_E, [1e3 * disk_law(ABSORBED * E_SWEEP, diameter) for diameter in DIAMETERS_E],
            linestyle="--", linewidth=1.1, color=BLACK, label="Disk law", zorder=3)
    log_diameter_axis(ax)
    ax.set_yscale("log")
    ax.set_ylim(3, 600)
    ax.set_yticks([5, 20, 50, 200], ["5", "20", "50", "200"])
    ax.yaxis.set_minor_locator(NullLocator())
    ax.set_ylabel("Peak rise (mK)", labelpad=2)
    ax.set_title("(a) Fixed irradiance")
    add_grid(ax)
    ax.legend(loc="upper left", **LEGEND)

    # (b) Fixed power-to-diameter ratio: nearly constant heating from 25 to 250 µm
    ax = add_axes_inches(fig, 2.80, bottom, width, height)
    mean, deviation = stored("bio_eqH_mean_K"), stored("bio_eqH_dev_pct") / 100.0
    ax.fill_between([25, 250], mean * (1 - deviation), mean * (1 + deviation), color=GREEN, alpha=0.22, linewidth=0,
                    zorder=2)
    ax.plot([25, 250], [mean, mean], linestyle="--", linewidth=1.1, color=GREEN, zorder=3)
    ax.plot(DIAMETERS_H, [stored(f"bio_eqH_{diameter}_K") for diameter in DIAMETERS_H], color=VERMILLION, marker="s",
            markersize=4.0, zorder=4, **MARK)
    ax.text(25, 0.37, f"Mean {results['bio_eqH_mean_K']} K\n±{results['bio_eqH_dev_pct']}%", ha="left", va="center",
            bbox=MASK, zorder=2.5)
    log_diameter_axis(ax)
    ax.set_ylim(0, 0.8)
    ax.set_yticks([0, 0.2, 0.4, 0.6, 0.8], ["0", "0.2", "0.4", "0.6", "0.8"])
    ax.set_ylabel("Peak rise (K)", labelpad=2)
    ax.set_title("(b) Fixed power / diameter")
    add_grid(ax)

    # (c) Three-grid refinement of the 100 µm reference spot
    ax = add_axes_inches(fig, 5.06, bottom, width, height)
    ax.plot(range(3), [stored(f"bio_f{level}_mK") for level in (3, 2, 1)], color=BLUE, marker="o", markersize=4.2,
            zorder=4, **MARK)
    ax.axhline(stored("bio_fext_mK"), linestyle="--", linewidth=0.9, color=BLACK, zorder=2)
    ax.text(-0.35, 18.83, f"Extrapolate {results['bio_fext_mK']}", ha="left", va="center", bbox=MASK, zorder=2.5)
    ax.set_xlim(-0.45, 2.45)
    ax.set_xticks(range(3), ["20×20", "40×40", "80×80"])
    ax.set_ylim(18.7, 19.9)
    ax.set_yticks([18.8, 19.2, 19.6], ["18.8", "19.2", "19.6"])
    ax.set_xlabel("Grid cells")
    ax.set_ylabel("Peak rise (mK)", labelpad=2)
    ax.set_title("(c) Grid refinement")
    add_grid(ax)
    save(fig, "fig2_bioheat", write_png="--png" in sys.argv)


if __name__ == "__main__":
    check_receipts()
    fig1_exposure_box()
    fig2_bioheat()
