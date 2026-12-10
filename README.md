# Whole-Domain Formal Verification of Ophthalmic Light-Safety and Pediatric Red-Light Retinal Exposure Bounds

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (`christopherhamiltonresearch@gmail.com`)  

## Verified Key Findings
- **Unmodified FormalGen Static & Dynamical Proof Artifacts (`84c9d2a5`):**
  - `static_maps` (`Static.lean`): 30 theorems, 56 audited declarations (`accepted = True`).
  - `continuous_chain` (`Dyn.lean`): 48 theorems, 93 audited declarations (`accepted = True`), proving exact Pennes bio-heat affine state conjugacy across a domain containing `dT(0) = 0`.
  - Companion `OptoFormalWave2.LightSafety` (8 theorems) + direct bridges `Projects.P04` (6 theorems) proving whole-box worst-case corner equivalence (`bridge_p04_whole_box_safety_iff`), pediatric irradiance amplification `1.3746x` (`+37.5%` for `14.5` vs `17.0 mm` eyes; `+17.2%` thermal), and conditional 2D circular-subtense collapse amplification (`33.33x` thermal / `1111.1x` photochemical on a `50 -> 1.5 mrad` circular-footprint collapse; vs. `33.3x` local dwell ratio for a 1D linear sweep).
- **Independent Multi-Physics Verification (`bwrap` sandbox):**
  - **JAX 3D Non-Paraxial Vector-Snell Ray Trace (38,809 rays):** On-axis Snell focusing compression `48393x`/`66520x` (`> 1000x` gated), nodal-ray geometric check `1.374554x` (error `0.00e+00`), and finite `3.0 mm` dilated-pupil spherical-aberration RMS softening `8.32%` to `1.2601x` (central-core bin ratio `1.3991x`).
  - **4D Continuous-Box Sampling Blind Spot:** `50,000` quasi-random Halton samples underestimate the true 4D worst-case supremum by `26.6%` (thermal) and `31.8%` (photochemical); Lean's corner and `32`-start L-BFGS-B agree to `0.00e+00`.
  - **2D Axisymmetric 4-Layer RPE-Choroid Pennes Bio-Heat PDE (`20x20 -> 40x40 -> 80x80`, `r = 2.0`):** Fine-grid Celik GCI `0.422%` (observed order `p = 1.738`, asymptotic ratio `0.9922`, energy balance `1.09e-13`). Reproduces lateral-conduction extended-source scaling (`10.64x` hotter at `250` vs `25 um` under equal irradiance, yet within `+/-6.0%` when holding Lean's `Phi_eye/d_ret` invariant) and confirms a `1.1678x` pediatric-to-adult steady RPE temperature rise (`1.693 K` vs `1.450 K` at `0.60 mW`, `5 mrad`).

## Regulatory & Clinical Notice
No copyrighted ISO 15004-2:2024 or ANSI Z80.36:2021 table limits are reproduced here; all ceiling values are strictly parameterized inputs. This repository does NOT constitute regulatory compliance clearance or clinical safety clearance.

---

## Commercial Evaluation & Licensing (Inbound Only)

- **Ophthalmic Instrument Engineering Verification Pack (Inbound Only):** Fixed-scope synthetic corner-case exposure & bio-heat verification scripts for internal optical-engineering pre-qualification ($5,000 evaluation / $15,000/yr organization license; held strictly inbound prior to peer-reviewed bench validation). This is an engineering verification pack—not regulatory compliance clearance, safety approval, or a standards database. See `LICENSE-COMMERCIAL.md`.
- **Inquiries:** `christopherhamiltonresearch@gmail.com`.
