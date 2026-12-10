#import "opto_paper.typ": opto_paper, R

#let data = json("../evidence/results.json")

#show: opto_paper.with(
  title: "Whole-Domain Formal Verification of Ophthalmic Light-Safety and Pediatric Red-Light Retinal Exposure Bounds",
  subtitle: "Machine-Checked Whole-Box Worst-Case Theorems, Subtense-Collapse Fault Amplification, and 2D Axisymmetric RPE-Choroid Bio-Heat Physics",
  authors: ("Christopher Hamilton, O.D.",),
  affiliations: ("Hamilton Eye, Brandon, Florida, USA", "christopherhamiltonresearch@gmail.com"),
  date: "December 9, 2026",
  keywords: (
    "ophthalmic light safety",
    "repeated low-level red light",
    "retinal phototoxicity",
    "retinal bio-heat transfer",
    "scanning laser safety",
    "ISO 15004-2",
    "FormalGen",
    "Lean 4",
  ),
  abstract: [
    Bench light-safety testing of ophthalmic instruments—including repeated low-level red-light (RLRL) devices for pediatric myopia control, scanning laser ophthalmoscopes (SLOs), and optical coherence tomographers (OCTs)—conventionally evaluates discrete adult reference states ($f_"eye" = 17.0$ mm) rather than the continuous multi-dimensional space of eye lengths, powers, angular subtenses, durations, and fault states. Independent radiometric measurements by Ostrin & Schill (2024) reported that commercial ≈650 nm RLRL devices can approach or exceed ANSI Z136.1 retinal maximum permissible exposure (MPE) limits during 180 s viewing, alongside a published clinical case report of outer-retinal damage after RLRL exposure (Liu et al., 2023). Using unmodified upstream FormalGen (Lean 4.12.0 + Mathlib, zero unproved axioms; Marom & Buehler, 2026), we machine-check two coupled proof artifacts: (1) a static exposure composition (#R(data, "fg_static_theorems") theorems, #R(data, "fg_static_axioms_audited") audited declarations) mapping corneal power, transmittance, focal length, angular subtense, and duration to retinal irradiance, diameter-cooled thermal hazard ratio $H_"th"$, and wavelength-agnostic photochemical hazard ratio $H_"ph"$ (applicable to 400–600 nm short-wavelength sources); and (2) a continuous-time dynamical composition (#R(data, "fg_dyn_theorems") theorems, #R(data, "fg_dyn_axioms_audited") declarations) proving exact affine state conjugacy of lumped Pennes bio-heat dynamics across a domain containing $Delta T(0) = 0$. Companion Lean modules (#R(data, "total_custom_theorems") theorems) prove that compliance across every point of the continuous 4D operating box holds *if and only if* it holds at the single worst-case corner $(Phi_"hi", f_"lo", alpha_"lo", t_"hi")$, prove exact short-eye focal-length amplification $(f_a / f_c)^2 =$ #R(data, "ped_amp_exact") (#R(data, "ped_amp_pct")% higher irradiance and #R(data, "ped_th_amp_pct")% higher thermal ratio at $14.5$ vs. $17.0$ mm), and prove conditional 2D circular-subtense collapse amplification ($alpha_"scan"/alpha_"stall"$ thermal, $(alpha_"scan"/alpha_"stall")^2$ photochemical). Four independent numerical falsifiers test model limits: 3D non-paraxial vector-Snell ray tracing in float64 JAX (#R(data, "jax_n_rays") rays; on-axis focusing compression #R(data, "jax_snell_focus_comp_ped")×/#R(data, "jax_snell_focus_comp_adult")×) confirms nodal-ray spot-area amplification (#R(data, "jax_chief_amp")) while showing 3 mm dilated-pupil spherical aberration softens RMS spot-area amplification by #R(data, "jax_finite_softening_pct")% to #R(data, "jax_finite_rms_amp")× (central-core ratio #R(data, "jax_core_irrad_amp")×); #R(data, "box_halton_n") quasi-random Halton parameter-box samples across two 4D projections ($alpha in [1.5, 100]$ mrad) miss #R(data, "box_Hth_gap_pct")% (thermal) and #R(data, "box_Hph_gap_pct")% (photochemical) of the true supremum, whereas Lean's corner and #R(data, "box_lbfgs_n")-start L-BFGS-B agree to #R(data, "box_max_excess")\; JAX RK4 (max error #R(data, "ode_rk4_max_all_err") K) and SciPy `DOP853` (#R(data, "ode_scipy_err") K) verify the lumped ODE; and an independent 2D axisymmetric 4-layer RPE-choroid finite-volume bio-heat solver (`20×20 → 40×40 → 80×80`, fine GCI #R(data, "bio_gci_fine_pct")%, $p =$ #R(data, "bio_p_obs"), energy imbalance #R(data, "bio_energy_imb")) reproduces lateral-conduction extended-source scaling (#R(data, "bio_ratio_250_25")× hotter at 250 vs. 25 µm at equal irradiance, within ±#R(data, "bio_eqH_dev_pct")% across 25–250 µm when holding $Phi_"eye"/d_"ret"$ constant) and a #R(data, "bio_rlrl_ped_ratio")× short-eye RPE rise (#R(data, "bio_rlrl_ped_K") K vs. #R(data, "bio_rlrl_adult_K") K at 0.60 mW, 5 mrad).
  ],
  epistemic_note: [
    Lean 4 proves exact whole-box corner equivalence, focal-length scaling, conditional circular-subtense collapse scaling, and lumped Pennes ODE uniqueness under the declared single-band geometric and parameterized ceiling equations. Independent JAX ray tracing, 4D optimization, ODE integrators, and 2D axisymmetric RPE-choroid bio-heat PDE simulations verify convergence and map where paraxial optics and lumped thermal models break down. Copyrighted ISO 15004-2:2024 and ANSI Z80.36:2021 table limits are never reproduced; ceiling constants are strictly parameterized inputs. This preprint does not constitute regulatory compliance clearance or clinical safety validation, which require calibrated spectroradiometric bench testing under licensed standards.
  ],
)

= Introduction

Repeated low-level red-light (RLRL) therapy (≈650 nm, 180 s twice daily) has shown clinically meaningful axial-length slowing in pediatric myopia trials (Jiang et al., 2022), yet a published clinical case report has documented bilateral outer-retinal and ellipsoid-zone disruption following RLRL laser exposure (Liu et al., 2023), and independent radiometric testing by Ostrin & Schill (2024) reported that commercial RLRL instruments can approach or exceed ANSI Z136.1 retinal maximum permissible exposure (MPE) limits (reporting thermal and photochemical MPE exceedances, while noting that retinal photochemical hazard limits under ICNIRP and ANSI frameworks primarily govern 400–600 nm short-wavelength radiation and thermal limits govern at 650 nm). More broadly, ophthalmic optical radiation frameworks—ISO 15004-2:2024, ANSI Z80.36:2021, ICNIRP (2013), and Delori, Webb & Sliney (2007)—govern clinical retinal imagers, scanning laser ophthalmoscopes (SLOs), optical coherence tomographers (OCTs), and photobiomodulation instruments.

A structural verification gap persists between discrete parameter checks and continuous clinical operating ranges. Ophthalmic light-safety standards define reference adult configurations ($f_"eye" = 17.0$ mm) and worst-case bench protocols, whereas automated computational audits over continuous clinical ranges often rely on discrete parameter sampling across shorter pediatric eyes (e.g., young or early/pre-myopic children and short pediatric globes imaged on OCT/SLO/RLRL, down to $f_"eye" approx 14.5$ mm, whereas older axially myopic children with elongated globes have larger $f_"eye"$ and lower geometric irradiance than the short-eye corner), output-power drift, source angular-subtense tolerances, exposure durations, and single-fault states such as a stalled scanning mirror. Using unmodified upstream FormalGen (Marom & Buehler, 2026) and Lean 4.12.0, we replace sampled parameter-space checks with machine-checked whole-box equivalence proofs across the full continuous range ($f_"eye" in [14.5, 19.0]$ mm), quantify the blind spot of quasi-random parameter-box sampling, and verify the lateral-conduction origin of diameter-cooled retinal thermal limits ($C_E$) with an independent 2D axisymmetric 4-layer RPE-choroid finite-volume bio-heat solver.

= Machine-Checked Whole-Box & Bio-Heat Theorems (Lean 4.12.0 + FormalGen)

== Unmodified FormalGen Proof Artifacts (Static & Continuous-Time)

We verify two complementary physical mechanisms with unmodified upstream FormalGen (Apache-2.0, zero `sorry`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. *Retinal Exposure & Hazard Composition (`static_maps`):* Maps operating point $(Phi_0, f_"eye", alpha, t, w_t)$ in exact SI units (`W`, `m`, `1`, `s`) through intraocular power $Phi_"eye" = tau_"oc" Phi_0$, spot diameter $d_"ret" = f_"eye" alpha$, retinal irradiance $E_"ret" = 4 Phi_"eye" / (pi d_"ret"^2)$ (`W/m²`), diameter-cooled thermal hazard ratio $H_"th" = (Phi_"eye" w_t) / (K_"th" d_"ret")$, and photochemical radiant-exposure hazard ratio $H_"ph" = (E_"ret" t) / Q_"lim"$. FormalGen machine-checks #R(data, "fg_static_theorems") theorems and #R(data, "fg_static_axioms_audited") audited declarations.
2. *Lumped Pennes Bio-Heat Conjugacy (`continuous_chain`):* Models retinal temperature rise $Delta T(t)$ governed by $dot(Delta T) = (P_"abs" - G_"perf" Delta T) / C_"th"$ on the verified domain $Delta T in (-0.1, 20.0)$ K (strictly containing ambient start $Delta T(0) = 0$ in its interior), mapped via exact affine state morphism $theta = P_"abs" / G_"perf" - Delta T$ to homogeneous decay $dot(theta) = -(G_"perf" / C_"th") theta$. FormalGen machine-checks #R(data, "fg_dyn_theorems") theorems and #R(data, "fg_dyn_axioms_audited") audited declarations.

== Direct Lean Bridges & Whole-Box Safety Proofs

Companion Lean modules (#R(data, "wave2_light_theorems") core light-safety theorems and #R(data, "bridge_p04_theorems") direct FormalGen bridge theorems; #R(data, "total_custom_theorems") theorems total) import both FormalGen proof artifacts via SHA-256-verified namespace wrappers and prove the domain theorems in Table 1 directly on FormalGen's emitted objects.

#figure(
  table(
    columns: (32%, 68%),
    inset: 4.8pt,
    stroke: 0.4pt + luma(170),
    fill: (x, y) => if y == 0 { rgb("#e9eff5") } else { none },
    [*Theorem Group*], [*Exact Formal Statement (Zero `sorry`; Standard Axioms Only)*],
    [Whole-Box Worst-Case Corner Equivalence \ #text(size: 7.4pt)[`whole_box_thermal_safety_iff`, `whole_box_photochemical_safety_iff` + FormalGen bridge]], [Over the continuous 4D operating boxes $[Phi_"lo", Phi_"hi"] times [f_"lo", f_"hi"] times [alpha_"lo", alpha_"hi"] times [w_"lo", w_"hi"]$ (thermal) and $[Phi_"lo", Phi_"hi"] times [f_"lo", f_"hi"] times [alpha_"lo", alpha_"hi"] times [t_"lo", t_"hi"]$ (photochemical), compliance $H <= 1$ holds at *every* interior and boundary point *if and only if* it holds at the single worst-case corner $(Phi_"hi", f_"lo", alpha_"lo", w_"hi")$ / $(Phi_"hi", f_"lo", alpha_"lo", t_"hi")$, lifted directly onto FormalGen's composed static map when $pi_c = pi$.],
    [Short-Eye Focal-Length Amplification \ #text(size: 7.4pt)[`pediatric_irradiance_amplification`, `pediatric_14p5_vs_17p0_witness` + FormalGen bridge]], [At equal corneal power and angular subtense, a shorter eye ($f_c < f_a$) amplifies FormalGen's retinal irradiance and photochemical hazard ratio by exactly $(f_a / f_c)^2$ (#R(data, "ped_amp_exact")× for 14.5 vs. 17.0 mm, proved $> 1.37$) and diameter-cooled thermal ratio by $f_a / f_c$ (#R(data, "ped_th_amp_exact")×).],
    [Conditional 2D Subtense-Collapse Scaling \ #text(size: 7.4pt)[`scan_stall_hazard_amplification` + FormalGen bridge]], [Comparing two modeled uniform 2D circular spot subtenses ($alpha_"stall" < alpha_"scan"$) at fixed intraocular power, duration, and thermal weight, FormalGen's thermal ratio scales by $alpha_"scan" / alpha_"stall"$ and photochemical ratio scales by $(alpha_"scan" / alpha_"stall")^2$.],
    [Lumped Pennes Uniqueness & Domain Inclusion \ #text(size: 7.4pt)[`pennesTempRise_unique`, `pennesTempRise_bounded_mono` + FormalGen bridge]], [Proves uniqueness and monotonicity of $Delta T(t) = (P_"abs"/G_"perf")(1 - e^(-(G_"perf"/C_"th") t))$ via the Mean Value Theorem, plus inclusion of the entire $t >= 0$ trajectory (including $Delta T(0) = 0$) inside FormalGen's verified dynamical domain whenever $P_"abs"/G_"perf" < 20$ K.],
  ),
  caption: [Machine-checked Lean 4.12.0 light-safety, whole-box, subtense-collapse, and lumped bio-heat theorems bridged directly to FormalGen's emitted proof artifacts.],
)

= Multi-Physics Verification & Model Breakdown Analysis

All numerical falsifiers execute deterministically offline against tolerances pre-registered prior to solver execution.

== Independent 3D Vector-Snell Ray Trace & Dilated-Pupil Aberration Softening

To test the paraxial retinal-spot law $d_"ret" = f_"eye" alpha$ without circularity, we trace #R(data, "jax_n_rays") exact 3D non-paraxial vector-Snell rays in float64 JAX through a spherical reduced-eye cornea ($n_"eye" = 1.336$, corneal radius $R_c = (n_"eye" - 1) f_"eye"$, retina at posterior focus $z_"ret" = n_"eye" f_"eye"$). First, to confirm active Snell refraction directly (since nodal chief rays pass unrefracted through $(0, 0, R_c)$), an on-axis 50 µm paraxial collimated beam compresses onto the retinal focus by #R(data, "jax_snell_focus_comp_ped")× (short 14.5 mm eye) and #R(data, "jax_snell_focus_comp_adult")× (17.0 mm adult eye) relative to an unrefracted straight-line baseline (gated $> 1000×$). Second, as a geometric regression check at $alpha = 10$ mrad, the nodal chief-ray spot-area (irradiance) ratio matches $(17.0 / 14.5)^2 =$ #R(data, "ped_amp_exact") (diameter ratio #R(data, "ped_th_amp_exact")) to machine precision (#R(data, "jax_chief_amp"), relative error #R(data, "jax_chief_rel_err")). Third, tracing a full 3.0 mm pupil reveals a genuine non-paraxial effect: steeper corneal curvature in the shorter reduced eye ($R_c = 4.872$ mm vs. $5.712$ mm) increases spherical aberration, enlarging the RMS blur disk and softening finite-pupil RMS spot-area amplification by #R(data, "jax_finite_softening_pct")% to #R(data, "jax_finite_rms_amp")× (while central-core bin flux density within $r <= 0.25 r_"parax"$ reaches #R(data, "jax_core_irrad_amp")×). Thus, paraxial $(f_a / f_c)^2$ gives the clean geometric baseline, while real finite-pupil irradiance depends on ocular spherical aberration and pupil diameter.

== 4D Continuous-Box Sampling Blind Spot, Pediatric RLRL, and Subtense-Collapse Audits

Over two wavelength-agnostic four-dimensional parameter-box projections matching Lean's separate $(Phi_"eye", f_"eye", alpha, w_t)$ thermal and $(Phi_"eye", f_"eye", alpha, t)$ photochemical coordinates ($Phi_"eye" in [0.05, 1.2]$ mW, $f_"eye" in [14.5, 19.0]$ mm, $alpha in [1.5, 100]$ mrad, $t in [10, 180]$ s, $w_t in [1, 4]$; where the photochemical box models short-wavelength 400–600 nm blue-rich SLO, fundus, and slit-lamp sources rather than 650 nm RLRL), #R(data, "box_halton_n") deterministic Halton quasi-random parameter samples achieve at most $H_"th" =$ #R(data, "box_Hth_halton") versus the proved corner supremum #R(data, "box_Hth_corner") (a #R(data, "box_Hth_gap_pct")% blind spot) and $H_"ph" =$ #R(data, "box_Hph_halton") versus #R(data, "box_Hph_corner") (a #R(data, "box_Hph_gap_pct")% blind spot; Figure 1B). Multi-start continuous L-BFGS-B optimization (#R(data, "box_lbfgs_n") starts per hazard) converges to the exact Lean corner with zero excess (`max_excess =` #R(data, "box_max_excess")).

Table 2 compares short-eye pediatric ($14.5$ mm) versus adult ($17.0$ mm) 650 nm, 180 s RLRL thermal scenarios ($tau_"oc" = 0.85$; thermal hazard governs at 650 nm) under an explicitly parameterized thermal reference ceiling ($K_"th,ref" =$ #R(data, "rlrl_Kth_ref") W/m, corresponding to ≈0.38 mW intraocular power into an adult 25.5 µm $alpha_"min"$ spot; the wavelength-agnostic $H_"ph"$ box uses $Q_"ref" =$ #R(data, "rlrl_Q_ref_J_cm2") J/cm#super[2] as an illustrative literature-scale input, not a licensed ISO/ANSI table lookup). Compact 1.5 mrad spots at 0.60–1.20 mW cross $H_"th" > 1$ in adults (#R(data, "rlrl_0p6_1p5_adult_Hth")–#R(data, "rlrl_1p2_1p5_adult_Hth")) and escalate further in short 14.5 mm eyes (#R(data, "rlrl_0p6_1p5_ped_Hth")–#R(data, "rlrl_1p2_1p5_ped_Hth")), consistent with Ostrin & Schill (2024). Under the conditional 2D circular-footprint model (comparing two uniform circular spot subtenses at fixed power, duration, and thermal weight), collapsing $alpha$ from 50 mrad to 1.5 mrad multiplies $H_"th"$ by #R(data, "stall_50_th")× and $H_"ph"$ by #R(data, "stall_50_ph")× (#R(data, "stall_100_th")× and #R(data, "stall_100_ph")× from 100 mrad to 1.5 mrad). Assigning fault factors to a physical scanning instrument requires measuring its actual scan dwell duty cycle and beam footprint: for example, a uniform 1D linear sweep of a 1.5 mrad spot across a 50 mrad line illuminates the field center for fraction $1.5 / 50$, yielding a local stalled-to-scanned dwell dose ratio of 33.3× rather than the 2D circular-area ratio 1111.1×.

#figure(
  image("../evidence/fig1_box_and_rlrl.png", width: 94%),
  caption: [(A) Parameterized thermal hazard ratio $H_"th"$ across short pediatric (14.5 mm) vs. adult (17.0 mm) eyes for 650 nm, 180 s RLRL scenarios ($K_"th,ref" =$ #R(data, "rlrl_Kth_ref") W/m). (B) Even 50,000 Halton quasi-random samples miss #R(data, "box_Hth_gap_pct")%–#R(data, "box_Hph_gap_pct")% of the true 4D worst-case supremum proved in Lean.],
)

#figure(
  table(
    columns: (38%, 15%, 15%, 16%, 16%),
    inset: 4.6pt,
    stroke: 0.4pt + luma(170),
    fill: (x, y) => if y == 0 { rgb("#e9eff5") } else { none },
    [*650 nm, 180 s RLRL Scenario*], [*Adult $H_"th"$*], [*Short Eye $H_"th"$*], [*Ratio (Th.)*], [*Ratio (Irrad.)*],
    [0.20 mW, 5.0 mrad (extended)], [#R(data, "rlrl_0p2_5_adult_Hth")], [#R(data, "rlrl_0p2_5_ped_Hth")], [#R(data, "ped_th_amp_exact")×], [#R(data, "ped_amp_exact")×],
    [0.60 mW, 5.0 mrad (extended)], [#R(data, "rlrl_0p6_5_adult_Hth")], [#R(data, "rlrl_0p6_5_ped_Hth")], [#R(data, "ped_th_amp_exact")×], [#R(data, "ped_amp_exact")×],
    [1.20 mW, 5.0 mrad (extended)], [#R(data, "rlrl_1p2_5_adult_Hth")], [#R(data, "rlrl_1p2_5_ped_Hth")], [#R(data, "ped_th_amp_exact")×], [#R(data, "ped_amp_exact")×],
    [0.60 mW, 1.5 mrad (compact)], [#R(data, "rlrl_0p6_1p5_adult_Hth")], [#R(data, "rlrl_0p6_1p5_ped_Hth")], [#R(data, "ped_th_amp_exact")×], [#R(data, "ped_amp_exact")×],
    [1.20 mW, 1.5 mrad (compact)], [#R(data, "rlrl_1p2_1p5_adult_Hth")], [#R(data, "rlrl_1p2_1p5_ped_Hth")], [#R(data, "ped_th_amp_exact")×], [#R(data, "ped_amp_exact")×],
  ),
  caption: [Parametric short pediatric (14.5 mm) vs. adult (17.0 mm) RLRL audit ($tau_"oc" = 0.85$, parameterized reference $K_"th,ref" =$ #R(data, "rlrl_Kth_ref") W/m). At 0.60 mW and 5.0 mrad, retinal irradiance increases from #R(data, "rlrl_0p6_5_adult_E") to #R(data, "rlrl_0p6_5_ped_E") mW/cm#super[2].],
)

== Independent 2D Axisymmetric 4-Layer RPE-Choroid Bio-Heat PDE & Lumped ODE Limits

Independent JAX float64 RK4 (`N = 400, 800, 1600`; all-grid max error #R(data, "ode_rk4_max_all_err") K $< 10^(-8)$ K, finest `N = 1600` error #R(data, "ode_rk4_1600_err") K, 4th-order ratio #R(data, "ode_rk4_ratio")) and SciPy `DOP853` (error #R(data, "ode_scipy_err") K) verify Lean's lumped Pennes solution `pennesTempRise` (Pennes, 1948). However, a lumped single-compartment ODE cannot explain *why* retinal thermal limits depend on spot diameter.

To test the thermal mechanism from first principles without circularity, we built a conservative 2D axisymmetric $(r, z)$ finite-volume Pennes bio-heat solver resolving four ocular layers: anterior neural retina/vitreous (`0–300 µm`), 10 µm absorbing RPE (`300–310 µm`, exact cell-integrated Beer-Lambert exponential attenuation $mu_"rpe" = -ln(0.5)/(10 space mu"m") approx 0.0693 space mu"m"^(-1)$ yielding 50% total absorption), 250 µm perfused choroid (`310–560 µm`, conservative low-perfusion baseline $rho_b c_b omega_b = 40,000$ W/(m#super[3]·K)), and 700 µm sclera (`560–1260 µm`, $k = 0.60$ W/(m·K)). Smoothly graded interface-aligned grids refined by exact uniform bisection ($r = 2.0$: `20×20 → 40×40 → 80×80`) achieve monotone grid convergence on the reference 100 µm spot ($E_"ret" = 1000$ W/m#super[2]): $Delta T_"peak"$ converges monotonically from #R(data, "bio_f3_mK") mK to #R(data, "bio_f2_mK") mK to #R(data, "bio_f1_mK") mK (Richardson extrapolation #R(data, "bio_fext_mK") mK), yielding observed order $p =$ #R(data, "bio_p_obs") (formal 2nd-order finite-volume scheme), fine-grid Celik GCI #R(data, "bio_gci_fine_pct")% (mid-grid GCI #R(data, "bio_gci_mid_pct")%), asymptotic ratio #R(data, "bio_asym_ratio"), and global energy-balance residual #R(data, "bio_energy_imb") (Celik et al., 2008).

#figure(
  image("../evidence/fig2_2d_bioheat_gci.png", width: 94%),
  caption: [(A) 2D axisymmetric RPE-choroid bio-heat steady-state $Delta T_"peak"$ under equal irradiance (1000 W/m#super[2]) tracks the Carslaw-Jaeger two-sided lateral-conduction disk law ($q d / (4 k)$) across small spots and saturates toward 1000 µm as finite-domain axial conduction to the isothermal ocular boundaries becomes dominant. (B) Holding Lean's diameter-cooled thermal ratio $Phi_"eye"/d_"ret" = 2.5$ W/m constant keeps $Delta T_"peak"$ invariant within ±#R(data, "bio_eqH_dev_pct")% across 25–250 µm (a #R(data, "bio_eqH_irrad_span")× irradiance span). Inset: 3-grid convergence ($p =$ #R(data, "bio_p_obs"), fine GCI #R(data, "bio_gci_fine_pct")%).],
)

The 2D PDE exposes three physical behaviors invisible to lumped ODEs:

1. *First-Principles Origin of Extended-Source Factor $C_E$:* Holding retinal irradiance constant (1000 W/m#super[2]), increasing spot diameter from 25 µm to 250 µm raises peak RPE temperature rise #R(data, "bio_ratio_250_25")× (from #R(data, "bio_T_25_mK") mK to #R(data, "bio_T_250_mK") mK), closely tracking two-sided Carslaw-Jaeger radial conduction ($q d / (4 k)$). By 1000 µm (#R(data, "bio_T_1000_mK") mK, #R(data, "bio_ratio_1000_25")×), finite-domain axial conduction to the isothermal boundaries saturates the rise—reproducing the transition toward $alpha_"max"$ in laser safety standards (under this conservative low-perfusion baseline of $40,000$ W/(m#super[3]·K), choroidal perfusion removes #R(data, "bio_perf_sink_pct")% of baseline heat and shifts the 1000 µm peak by #R(data, "bio_perf_1000_delta_pct")%; physiological submacular choroidal perfusion is roughly an order of magnitude higher, ≈5–9 × 10#super[5] W/(m#super[3]·K), which further lowers large-spot steady-state temperature rise relative to this conservative upper bound).
2. *Direct Validation of Lean's Diameter-Cooled Ratio $H_"th"$:* Holding $Phi_"eye" / d_"ret" = 2.5$ W/m constant across 25–250 µm (a #R(data, "bio_eqH_irrad_span")× change in irradiance and 10× change in power) holds steady-state $Delta T_"peak"$ across all four simulated diameters at #R(data, "bio_eqH_25_K") K (25 µm), #R(data, "bio_eqH_50_K") K (50 µm), #R(data, "bio_eqH_100_K") K (100 µm), and #R(data, "bio_eqH_250_K") K (250 µm)—4-point mean #R(data, "bio_eqH_mean_K") K with ±#R(data, "bio_eqH_dev_pct")% max deviation (falling conservatively to #R(data, "bio_eqH_1000_K") K at 1000 µm as axial cooling assists).
3. *Short-Eye 2D Bio-Heat Amplification & Clinical Context:* At 0.60 mW, 5.0 mrad RLRL exposure, 2D finite-volume simulation yields $Delta T_"peak" =$ #R(data, "bio_rlrl_ped_K") K in a 14.5 mm short pediatric eye versus #R(data, "bio_rlrl_adult_K") K in a 17.0 mm adult eye—a #R(data, "bio_rlrl_ped_ratio")× rise closely matching Lean's linear thermal scaling $17.0 / 14.5 =$ #R(data, "ped_th_amp_exact")×. While ≈1.5–1.7 K is well below acute photocoagulation thresholds, twice-daily 180 s foveal exposure becomes substantially more sensitive when spot subtense tightens (e.g., 1.5 mrad crossing $H_"th" > 1$ in Table 2), RPE melanin absorption increases, or fixation locks onto the fovea.

= Verification Scope, Limitations, and Disclosures

#figure(
  table(
    columns: (25%, 75%),
    inset: 4.8pt,
    stroke: 0.4pt + luma(170),
    fill: (x, y) => if y == 0 { rgb("#e9eff5") } else { none },
    [*Epistemic Layer*], [*Scope & Verification Status in This Study*],
    [Mathematically Proved (Lean 4.12.0)], [Whole-box 4D worst-case corner equivalence (thermal and photochemical), short-eye focal-length amplification ($(f_a/f_c)^2$ irradiance, $f_a/f_c$ thermal), conditional 2D circular-subtense collapse scaling, and lumped Pennes ODE uniqueness and domain inclusion, directly bridged to FormalGen's static and continuous-time proof artifacts (zero `sorry`; standard axioms only). Strictly covers separable single-band models; non-monotonic spectral action curves and pulse-train additivity require multi-band analysis.],
    [Numerically Verified (JAX + 2D FV PDE)], [3D vector-Snell ray trace (#R(data, "jax_n_rays") rays, finite 3 mm pupil spherical-aberration RMS softening #R(data, "jax_finite_softening_pct")%); 50,000-sample Halton blind spot (#R(data, "box_Hth_gap_pct")%–#R(data, "box_Hph_gap_pct")%) vs. 32-start L-BFGS-B exact corner match (`0.00e+00`); JAX RK4 and SciPy `DOP853` ODE checks ($< 10^(-8)$ K); uniform $r = 2.0$ 2D RPE-choroid bio-heat GCI (fine #R(data, "bio_gci_fine_pct")%, energy balance #R(data, "bio_energy_imb")) reproducing $C_E$ scaling and short-eye RPE rise (#R(data, "bio_rlrl_ped_ratio")×).],
    [Requires Bench / Clinical Validation], [The 2D bio-heat solver assumes homogeneous thermal conductivity (0.60 W/(m·K)), uniform top-hat retinal illumination, fixed 50% RPE absorption, and a conservative low choroidal perfusion baseline (40,000 W/(m#super[3]·K), roughly an order of magnitude below physiological submacular choroidal flow, making large-spot steady-state temperature estimates conservative); individual RPE melanin variation across ethnicities, pupil constriction reflexes, and fixational eye motion alter real in-vivo retinal heating. No copyrighted ISO 15004-2:2024 or ANSI Z80.36:2021 table limits are reproduced, and real device qualification requires calibrated spectroradiometric bench testing under licensed standards.],
  ),
  caption: [Explicit separation of formally proved single-band light-safety mathematics, multi-physics verification, and clinical/regulatory boundaries.],
)

== Reproducibility, Licensing, and Commercial Disclosures

All single-band Lean 4.12.0 proofs (including the unmodified upstream FormalGen proof artifacts under Apache-2.0; Marom & Buehler, 2026), 3D vector-Snell ray-trace code, 2D axisymmetric bio-heat solver, and raw numerical tables are maintained as an open-research package (Apache-2.0) and are available in full upon request ahead of public archival. *Commercial and financial disclosures:* The author is developing separate proprietary multi-band spectral, pulse-train, and multi-fault instrument-verification software for ophthalmic device manufacturers; that proprietary software is not included in this open-research preprint. The author has no financial interest in any RLRL, SLO, OCT, or clinical imaging manufacturer.

= References

#set text(size: 8.7pt)
#set par(leading: 0.45em)

1. Celik, I. B., Ghia, U., Roache, P. J., Freitas, C. J., Coleman, H., & Raad, P. E. (2008). Procedure for estimation and reporting of uncertainty due to discretization in CFD applications. _Journal of Fluids Engineering_, 130(7), 078001. DOI: `10.1115/1.2960953`.
2. Delori, F. C., Webb, R. H., & Sliney, D. H. (2007). Maximum permissible exposures for ocular safety (ANSI 2000), with emphasis on ophthalmic devices. _Journal of the Optical Society of America A_, 24(5), 1250–1265. DOI: `10.1364/josaa.24.001250`, PMID: `17429471`.
3. International Commission on Non-Ionizing Radiation Protection (ICNIRP) (2013). ICNIRP guidelines on limits of exposure to laser radiation of wavelengths between 180 nm and 1,000 µm. _Health Physics_, 105(3), 271–295. DOI: `10.1097/HP.0b013e3182983fd4`, PMID: `30522251`.
4. International Organization for Standardization / American National Standards Institute. ISO 15004-2:2024 (_Ophthalmic instruments — Fundamental requirements and test methods — Part 2: Light hazard protection_) and ANSI Z80.36:2021 (_Light Hazard Protection for Ophthalmic Instruments_).
5. Jiang, Y., Zhu, Z., Tan, X., Kong, X., Zhong, H., Zhang, J., Xiong, R., Yuan, Y., Zeng, J., Morgan, I. G., & He, M. (2022). Effect of repeated low-level red-light therapy for myopia control in children: a multicenter randomized controlled trial. _Ophthalmology_, 129(5), 509–519. DOI: `10.1016/j.ophtha.2021.11.023`, PMID: `34863776`.
6. Liu, H., Yang, Y., Guo, J., Peng, J., & Zhao, P. (2023). Retinal damage after repeated low-level red-light laser exposure. _JAMA Ophthalmology_, 141(7), 693–695. DOI: `10.1001/jamaophthalmol.2023.1548`, PMID: `37227712`.
7. Marom, L., & Buehler, M. J. (2026). FormalGen: Agentic formalization and verification of physical mechanisms for compositional design. _arXiv:2611.41809_, `https://github.com/lamm-mit/FormalGen` (Apache-2.0).
8. Ostrin, L. A., & Schill, A. W. (2024). Red light instruments for myopia exceed safety limits. _Ophthalmic and Physiological Optics_, 44(2), 241–248. DOI: `10.1111/opo.13272`, PMID: `38180093`, PMCID: `PMC10922340`.
9. Pennes, H. H. (1948). Analysis of tissue and arterial blood temperatures in the resting human forearm. _Journal of Applied Physiology_, 1(2), 93–122. DOI: `10.1152/jappl.1948.1.2.93` (1998 reprint PMID: `9714612`).
