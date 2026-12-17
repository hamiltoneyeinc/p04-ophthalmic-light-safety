# Whole-Domain Formal Verification of Ophthalmic Light-Safety and Pediatric Red-Light Retinal Exposure Bounds

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Figure script](paper/make_figures.py) · [Results](evidence/results.json) · [Expected gates](evidence/expected.json) · [Historical receipt](evidence/receipt.json) · [Lean audit](evidence/lean_audit.json) · [Demo](demo/rlrl_safety_demo.py) · [Lean proofs](lean/) · [License](LICENSE)

- **Preprint PDF (9 pages, v1.1.0):** [`paper/paper.pdf`](paper/paper.pdf) (SHA-256 `a257d37be82ec3bfc7663b4dfce28e62d8fedfcaeb702f633189df3dd856e334`)
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25332265`](https://doi.org/10.5281/zenodo.25332265) (evergreen concept DOI: [`10.5281/zenodo.25052800`](https://doi.org/10.5281/zenodo.25052800); historical `v1.0.0`: [`10.5281/zenodo.25052801`](https://doi.org/10.5281/zenodo.25052801))

## Abstract
Bench light-safety tests of ophthalmic instruments evaluate selected reference states, such as a modeled adult eye with a `17.0 mm` focal length. Clinical use covers continuous ranges of eye length, power, angular subtense, and duration. We prove in Lean 4 that single-band thermal and photochemical hazard ratios stay at or below `1` over a whole operating box if and only if they do so at one worst-case corner. At equal corneal power and subtense, a modeled `14.5 mm` short eye has about `37.5%` higher retinal irradiance and a `17.2%` higher thermal ratio than a modeled `17.0 mm` eye. Shrinking a uniform circular spot from `50` to `1.5 mrad` at fixed power multiplies the two ratios by about `33.33` and `1111.1`. Bridge theorems carry these results to proof artifacts emitted by FormalGen. Numerical studies then test the models: the best of `50,000` quasi-random samples falls `26.6%` (thermal) and `31.8%` (photochemical) below the proved corner; ray tracing through a `3.0 mm` pupil lowers the root-mean-square-area irradiance amplification from `1.3746` to `1.2601` while raising the central-core ratio to `1.3991`; in a four-layer bio-heat model, peak heating at a fixed ratio of power to spot diameter varies by only `±6.0%` from `25` to `250 µm`; and for one repeated low-level red-light scenario (`0.60 mW`, `5.0 mrad`), the modeled steady temperature rise is `1.1678` times larger in the modeled `14.5 mm` eye (`1.693 K` vs `1.450 K`). The hazard ceilings are illustrative inputs, not limits from ISO 15004-2 or ANSI Z80.36. The study provides neither regulatory clearance nor clinical safety validation, which require calibrated bench testing under licensed standards.

## Verified Key Findings
- **Unmodified FormalGen Static & Dynamical Proof Artifacts (`84c9d2a5`):**
  - `static_maps` (`Static.lean`): 30 theorems, 56 audited declarations (`accepted = True`, zero `sorry`, standard axioms only).
  - `continuous_chain` (`Dyn.lean`): 48 theorems, 93 audited declarations (`accepted = True`), proving a certified forward trajectory map carrying Pennes bio-heat solutions on `(-0.1, 20) K` (containing `dT(0) = 0`) onto their image in `(-25, 105) K` (conjugacy onto its image).
  - Companion `OptoFormalWave2.LightSafety` (8 theorems) + direct bridges `Projects.P04` (6 theorems; all 14 audited in `lean/Projects/P04Audit.lean`, requiring `pi_c = pi` and `tau_oc > 0` where applicable) proving whole-box worst-case corner equivalence at threshold `1` (`bridge_p04_whole_box_safety_iff` across 5 coordinates `Phi_0, f_eye, alpha, t, w_t`, with `H_th` increasing in `w_t` and `H_ph` increasing in `t`), modeled short-eye irradiance amplification `1.3746x` (`+37.5%` for `14.5` vs `17.0 mm` eyes; `+17.2%` thermal), and conditional circular-subtense collapse amplification (`33.33x` thermal / `1111.1x` photochemical on a `50 -> 1.5 mrad` circular-footprint collapse; vs. `33.33x` local dwell ratio for a 1D linear sweep).
- **Independent Multi-Physics Verification (`bwrap` sandbox):**
  - **JAX 3D Non-Paraxial Vector-Snell Ray Trace (`38,809` rays per eye):** On-axis `50 µm`-radius collimated-beam Snell focusing compression `48393x`/`66520x` (gate `1000`), nodal-ray geometric check `1.374554x` (relative error `0`), and finite `3.0 mm` dilated-pupil spherical-aberration RMS-area softening `8.32%` to `1.2601x` (central-core bin ratio `1.3991x`).
  - **4D Continuous-Box Sampling Blind Spot:** `50,000` quasi-random Halton samples fall `26.6%` (thermal) and `31.8%` (photochemical) below the proved worst-case corner; Lean's corner and `32`-start L-BFGS-B show `0` excess above the corner in double precision.
  - **2D Axisymmetric 4-Layer RPE-Choroid Pennes Bio-Heat PDE (`20×20 → 40×40 → 80×80`, `r = 2.0`):** Fine-grid Celik GCI `0.422%` (observed order `p = 1.738`, asymptotic ratio `0.9922`, maximum discrete energy residual `1.09e-13` across 15 grid and spot-size solves excluding the two RLRL solves; gate `1e-9`). Under equal irradiance, peak heating rises `10.64x` from `25` to `250 µm` (lying `9%` to `18%` below the infinite-medium disk law across `25–250 µm`, and `38%` below it at `1000 µm`); rescaling to fixed `Phi_eye/d_ret = 2.5 W/m` yields `0.581 K ± 6.0%` over `25–250 µm`; and the `0.60 mW, 5.0 mrad` RLRL scenario gives `1.1678x` higher steady RPE heating in the modeled `14.5 mm` eye (`1.693 K` vs `1.450 K`, with no injury threshold or repeated-session safety margin modeled).

## Verify Released Artifacts & Reproduce Figures, Paper & Demo (Offline)
To verify the integrity of the downloaded release files without rebuilding:

```bash
sha256sum -c SHA256SUMS
```

To regenerate the vector figures and manuscript PDF from source (requires Python 3.12+ with `numpy`, `matplotlib` — release PDFs were rendered with `matplotlib 3.11.2` and embed its producer string — the `Liberation Sans` system font, and `typst 0.15.1`):

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
```

To run the standalone illustrative corner-case demo:

```bash
python3 demo/rlrl_safety_demo.py
```

*(Note on `demo/rlrl_safety_demo.py`: the demo evaluates BOTH illustrative ceilings `H_th` and `H_ph` together and returns `whole_box_safe_under_param_limits = false` whenever either ratio exceeds `1`, e.g., even with `--alpha-lo 5` where `H_th = 0.469` and `H_ph = 2.224`. Its combined Boolean therefore answers a different question from the 650 nm thermal-only Table 2 in the paper, where `H_ph` is assigned to short-wavelength sources.)*

External-environment proof & full study replay commands (not self-contained in this public archive; require the unbundled inputs listed below):

```bash
# Inside an external Lean 4.12.0 + Mathlib + FormalGen (Static, Dyn) project:
lake build OptoFormalWave2.LightSafety Projects.P04 Projects.P04Audit
# Inside the external JAX + SciPy + bwrap sandbox environment with verify_p04.sh & formalgen_p04.py:
python3 sim/run_p04_study.py
```

*(Note on byte-for-byte regeneration and full proof/simulation replay: Using a different `matplotlib` version updates the PDF producer metadata inside `paper/figures/*.pdf` and changes the SHA-256 digests of regenerated PDFs relative to `SHA256SUMS`, even when plotted geometry matches. Rebuilding the Lean 4.12.0 proofs requires an external Lean project bundling Mathlib and FormalGen's `Static` and `Dyn` modules; re-running `sim/run_p04_study.py` requires JAX, SciPy, the unbundled replay script `verify_p04.sh`, `formalgen_p04.py` and its two driver summaries, and the `bwrap` sandbox runner. The preserved historical `evidence/receipt.json` records digests from an earlier build — PDF `3a68d58e...`, `results.json` `e985a30d...`, and figure 2 `8b31462e...` — distinct from the locked v1.0.0 files `6a2c0611...`, `53e5f7a9...`, and `ba4050a2...`, and the v1.1.0 PDF above; the preserved historical `review/adversarial_review_receipt.json` summarizes the energy residual as `<= 1e-13`, whereas `evidence/receipt.json` and `evidence/results.json` record `1.09e-13`, passing the `1e-9` gate.)*

## Release History
- **v1.1.0 (2026-12-17):** Rewrites the manuscript to Rule 18 house style with clickable DOI and arXiv links across references (`paper/refs.yml`, preserving verified PubMed IDs including `PMID 34863776` for Jiang et al., 2022 and exact Celik `p. 078001`), redraws Figures 1–2 as pure `Liberation Sans` vector PDFs (`paper/make_figures.py`, verifying 34 closed-form/Halton/GCI values and bio-heat rescaling against `evidence/results.json`), removes obsolete duplicate raster copies `paper/fig1_p04_box_and_rlrl.png` and `paper/fig2_p04_2d_bioheat_gci.png` (preserved verbatim in `evidence/`), and corrects v1.0.0 inaccuracies on thermal worst-case weight coordinate (`w_hi`), 5-coordinate bridge scope and `tau_oc > 0` hypotheses, forward trajectory-map image qualification, threshold-1 vs. supremum rescaling, RMS-area vs. central-core finite-pupil ratios, ray/energy-residual scopes, disk-law gap (`9%–18%` over `25–250 µm`, `38%` at `1000 µm`), rescaled fixed-ratio sweep, steady-state thermal injury-margin limits, and omitted unstored points. All v1.0.0 Lean files, study scripts, demo, and evidence receipts are preserved unchanged.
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
