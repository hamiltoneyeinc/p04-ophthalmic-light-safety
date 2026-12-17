# Whole-Domain Formal Verification of Ophthalmic Light-Safety and Pediatric Red-Light Retinal Exposure Bounds

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Figure script](paper/make_figures.py) · [Results](evidence/results.json) · [Expected gates](evidence/expected.json) · [Historical receipt](evidence/receipt.json) · [Lean audit](evidence/lean_audit.json) · [Demo](demo/rlrl_safety_demo.py) · [Lean proofs](lean/) · [License](LICENSE)

- **Preprint PDF (9 pages, v1.1.0):** [`paper/paper.pdf`](paper/paper.pdf) (SHA-256 `9f1f2168a42b471acadd92f2c1dd88a5b7661b5a4f21fb1549088745c3ff9a41`)
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25332265`](https://doi.org/10.5281/zenodo.25332265) (evergreen concept DOI: [`10.5281/zenodo.25052800`](https://doi.org/10.5281/zenodo.25052800); historical `v1.0.0`: [`10.5281/zenodo.25052801`](https://doi.org/10.5281/zenodo.25052801))

## Verified Key Findings
- **Unmodified FormalGen Static & Dynamical Proof Artifacts (`84c9d2a5`):**
  - `static_maps` (`Static.lean`): 30 theorems, 56 audited declarations (`accepted = True`, zero `sorry`, standard axioms only).
  - `continuous_chain` (`Dyn.lean`): 48 theorems, 93 audited declarations (`accepted = True`), proving exact Pennes bio-heat affine state conjugacy across a domain containing `dT(0) = 0`.
  - Companion `OptoFormalWave2.LightSafety` (8 theorems) + direct bridges `Projects.P04` (6 theorems; all 14 audited in `lean/Projects/P04Audit.lean`) proving whole-box worst-case corner equivalence at threshold `1` (`bridge_p04_whole_box_safety_iff` across 5 coordinates `Phi_0, f_eye, alpha, t, w_t`, with thermal worst case at largest weight `w_hi`), short-eye irradiance amplification `1.3746x` (`+37.5%` for `14.5` vs `17.0 mm` eyes; `+17.2%` thermal), and conditional circular-subtense collapse amplification (`33.33x` thermal / `1111.1x` photochemical on a `50 -> 1.5 mrad` circular-footprint collapse; vs. `33.33x` local dwell ratio for a 1D linear sweep).
- **Independent Multi-Physics Verification (`bwrap` sandbox):**
  - **JAX 3D Non-Paraxial Vector-Snell Ray Trace (`38,809` rays per eye):** On-axis `50 µm`-radius collimated-beam Snell focusing compression `48393x`/`66520x` (gate `1000`), nodal-ray geometric check `1.374554x` (relative error `0`), and finite `3.0 mm` dilated-pupil spherical-aberration RMS softening `8.32%` to `1.2601x` (central-core bin ratio `1.3991x`).
  - **4D Continuous-Box Sampling Blind Spot:** `50,000` quasi-random Halton samples fall `26.6%` (thermal) and `31.8%` (photochemical) below the proved worst-case corner; Lean's corner and `32`-start L-BFGS-B show `0` excess above the corner in double precision.
  - **2D Axisymmetric 4-Layer RPE-Choroid Pennes Bio-Heat PDE (`20×20 → 40×40 → 80×80`, `r = 2.0`):** Fine-grid Celik GCI `0.422%` (observed order `p = 1.738`, asymptotic ratio `0.9922`, maximum discrete energy residual `1.09e-13` across 15 grid and spot-size solves excluding the two RLRL solves). Under equal irradiance, peak heating rises `10.64x` from `25` to `250 µm` (lying `9%` to `38%` below the infinite-medium disk law); rescaling to fixed `Phi_eye/d_ret = 2.5 W/m` yields `0.581 K ± 6.0%` over `25–250 µm`; and the `0.60 mW, 5.0 mrad` RLRL scenario gives `1.1678x` higher steady RPE heating in the `14.5 mm` eye (`1.693 K` vs `1.450 K`).

## Reproduce Figures, Paper & Demo (Offline)
Requires Python 3.12+ with `numpy`, `matplotlib`, and the `Liberation Sans` system font (for `paper/make_figures.py`), plus `typst` (`0.15.1`):

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
python3 demo/rlrl_safety_demo.py
sha256sum -c SHA256SUMS
```

*(Note on full proof & simulation replay: Rebuilding the Lean 4.12.0 proofs requires an external Lean project bundling Mathlib and FormalGen's `Static` and `Dyn` modules; re-running `sim/run_p04_study.py` requires JAX, SciPy, the unbundled replay script `verify_p04.sh`, `formalgen_p04.py` and its two driver summaries, and the `bwrap` sandbox runner. The preserved historical `evidence/receipt.json` records digests from an earlier build — PDF `3a68d58e...`, `results.json` `e985a30d...`, and figure 2 `8b31462e...` — distinct from the locked v1.0.0 files `6a2c0611...`, `53e5f7a9...`, and `ba4050a2...`, and the v1.1.0 PDF above.)*

## Release History
- **v1.1.0 (2026-12-17):** Rewrites the manuscript to Rule 18 house style with clickable DOI and arXiv links across references (`paper/refs.yml`, preserving verified PubMed IDs including `PMID 34863776` for Jiang et al., 2022 and exact Celik `p. 078001`), redraws Figures 1–2 as pure `Liberation Sans` vector PDFs (`paper/make_figures.py`, verifying 34 closed-form/Halton/GCI values and bio-heat rescaling against `evidence/results.json`), removes obsolete duplicate raster copies `paper/fig1_p04_box_and_rlrl.png` and `paper/fig2_p04_2d_bioheat_gci.png` (preserved verbatim in `evidence/`), and corrects v1.0.0 inaccuracies on thermal worst-case coordinate (`w_hi`), 5-coordinate bridge scope, threshold-1 vs. supremum rescaling, ray count per eye, `50 µm` beam radius, 15-solve energy residual scope, disk-law gap (`9%–38%`), rescaled fixed-ratio sweep, and omitted `500 µm`/`50 µm` unstored points. All v1.0.0 Lean files, study scripts, demo, and evidence receipts are preserved unchanged.
- **v1.0.0 (2026-12-09):** First public release (`10.5281/zenodo.25052801`).

## Regulatory & Clinical Notice
No copyrighted ISO 15004-2:2024 or ANSI Z80.36:2021 table limits are reproduced here; all ceiling values are strictly parameterized inputs. This repository does NOT constitute regulatory compliance clearance or clinical safety clearance.

## Citation
```bibtex
@misc{hamilton2026p04lightsafety,
  author    = {Hamilton, Christopher},
  title     = {Whole-Domain Formal Verification of Ophthalmic Light-Safety and Pediatric Red-Light Retinal Exposure Bounds},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  version   = {1.1.0},
  doi       = {10.5281/zenodo.25332265},
  url       = {https://doi.org/10.5281/zenodo.25332265}
}
```

---

## Commercial Evaluation & Licensing (Inbound Only)

- **Ophthalmic Instrument Engineering Verification Pack (Inbound Only):** Fixed-scope synthetic corner-case exposure & bio-heat verification scripts for internal optical-engineering pre-qualification ($5,000 evaluation / $15,000/yr organization license; held strictly inbound prior to peer-reviewed bench validation). This is an engineering verification pack—not regulatory compliance clearance, safety approval, or a standards database. See `LICENSE-COMMERCIAL.md`.
- **Inquiries:** `christopherhamiltonresearch@gmail.com`.
