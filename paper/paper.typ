// Compile from the repository root: typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
#import "opto_paper.typ": opto_paper, R, doi_link, toprule, midrule, bottomrule

#let data = json("../evidence/results.json")
#let expected = json("../evidence/expected.json")
#let receipt = json("../evidence/receipt.json")
#let audit = json("../evidence/lean_audit.json")
#let limits = expected.tolerances
#let frozen = expected.frozen_parameters

#let num(key) = float(R(data, key))
#let pow10(x) = $10^(#int(calc.round(calc.log(x))))$
#let sci(value) = {
  let (mantissa, exponent) = value.split("e")
  if float(mantissa) == 0 { $0$ } else { $#mantissa times 10^(#int(exponent))$ }
}

// Print the magnitude of a float with a fixed number of decimals.
#let fixed(x, digits) = {
  let unit = calc.pow(10, digits)
  let scaled = int(calc.round(calc.abs(x) * unit))
  let fraction = str(calc.rem(scaled, unit))
  str(calc.quo(scaled, unit)) + "." + "0" * (digits - fraction.len()) + fraction
}

// Theorem and audit counts come from the Lean sources and must match the receipts.
#let count_lines(path, prefix) = read(path).matches(regex("(?m)^" + prefix + " ")).len()
#let n_static = count_lines("../lean/FormalGenP04StaticCertificate.lean", "theorem")
#let n_dyn = count_lines("../lean/FormalGenP04DynCertificate.lean", "theorem")
#let n_library = count_lines("../lean/OptoFormalWave2/LightSafety.lean", "theorem")
#let n_bridge = count_lines("../lean/Projects/P04.lean", "theorem")
#let n_audited = count_lines("../lean/Projects/P04Audit.lean", "#print axioms")
#assert.eq(str(n_static), data.fg_static_theorems)
#assert.eq(str(n_dyn), data.fg_dyn_theorems)
#assert.eq(str(count_lines("../lean/FormalGenP04StaticCertificate.lean", "#print axioms")), data.fg_static_axioms_audited)
#assert.eq(str(count_lines("../lean/FormalGenP04DynCertificate.lean", "#print axioms")), data.fg_dyn_axioms_audited)
#assert.eq(str(n_library), data.wave2_light_theorems)
#assert.eq(str(n_bridge), data.bridge_p04_theorems)
#assert.eq(str(n_library + n_bridge), data.total_custom_theorems)
#assert.eq(n_audited, n_library + n_bridge)
#assert.eq((n_library, n_bridge, n_audited), (audit.wave2_light_count, audit.p04_bridge_count, audit.total_audited_count))
// The namespace wrappers repeat the emitted theorems and contain no audit commands.
#for (name, total) in (("P04StaticCert", n_static), ("P04DynCert", n_dyn)) {
  assert.eq(count_lines("../lean/Projects/" + name + ".lean", "theorem"), total)
  assert.eq(count_lines("../lean/Projects/" + name + ".lean", "#print axioms"), 0)
}
#assert(audit.passed and audit.static_wrapper.deterministic_transform_verified and audit.dyn_wrapper.deterministic_transform_verified)
#assert.eq(audit.static_wrapper.certificate_sha256.slice(0, 12), data.fg_static_sha_short)
#assert.eq(audit.dyn_wrapper.certificate_sha256.slice(0, 12), data.fg_dyn_sha_short)
#assert.eq(receipt.vendor.vendor_commit.slice(0, 8), data.vendor_commit_short)

// Every gate must pass, and the reported values must lie inside the declared tolerances.
#assert.eq(receipt.checks.len(), 14)
#assert(receipt.all_passed and receipt.checks.all(c => c.passed))
#for (key, value) in receipt.metrics { assert.eq(value, R(data, key)) }
#assert(num("jax_chief_rel_err") <= limits.jax_pediatric_amp_rel_err_max)
#assert(num("box_max_excess") <= limits.box_4d_adversarial_excess_max)
#assert(num("ode_rk4_max_all_err") <= limits.pennes_rk4_max_err_K_max)
#assert(num("ode_rk4_ratio") >= limits.pennes_rk4_order_ratio_min and num("ode_rk4_ratio") <= limits.pennes_rk4_order_ratio_max)
#assert(num("ode_scipy_err") <= limits.pennes_scipy_err_K_max)
#assert(num("bio_gci_fine_pct") <= 100 * limits.bioheat_2d_gci_fine_rel_max)
#assert(num("bio_energy_imb") <= limits.bioheat_2d_energy_balance_rel_max)
#assert(num("bio_ratio_250_25") >= limits.bioheat_2d_spot_scaling_ratio_min)

// Values derived from the receipts.
#let amp = calc.pow(frozen.f_adult_m / frozen.f_pediatric_m, 2)
#assert(calc.abs(amp - frozen.pediatric_amp_exact) <= limits.frozen_analytical_abs_err_max)
#assert.eq(fixed(amp, 4), R(data, "ped_amp_exact"))
// Percentage by which the solver falls below the infinite-medium disk law, q d / (4 k) with q = 0.5 E.
#let disk_gap(rise_K, irradiance, diameter_um) = {
  let disk = frozen.rpe_absorption_frac * irradiance * diameter_um * 1e-6 / (4 * frozen.k_tissue_W_mK)
  str(int(calc.round(100 * (1 - rise_K / disk))))
}
#let gap_E(d) = disk_gap(num("bio_T_" + str(d) + "_mK") / 1000, 1000, d)
#let gap_50 = disk_gap(num("bio_eqH_50_K"), 4 * 2.5 / (calc.pi * 50e-6), 50)

// Study inputs that the text states as plain numbers.
#assert.eq((frozen.f_pediatric_m, frozen.f_adult_m, frozen.alpha_min_rad), (0.0145, 0.0170, 0.0015))
#assert.eq((frozen.rlrl_duration_s, frozen.rlrl_wavelength_nm), (180.0, 650.0))
#assert.eq((frozen.k_tissue_W_mK, frozen.perfusion_W_m3K, frozen.rpe_absorption_frac), (0.6, 40000.0, 0.5))

#let repo = "https://github.com/hamiltoneyeinc/p04-ophthalmic-light-safety"

#show: opto_paper.with(
  title: "Whole-Domain Formal Verification of Ophthalmic Light-Safety and Pediatric Red-Light Retinal Exposure Bounds",
  running_title: "Ophthalmic Light-Safety and Retinal Exposure Bounds",
  subtitle: [Machine-Checked Whole-Box Worst-Case Theorems, Subtense-Collapse Fault Amplification, and 2D Axisymmetric RPE-Choroid Bio-Heat Physics],
  authors: ("Christopher Hamilton, O.D.",),
  affiliations: ("Hamilton Eye, Brandon, Florida, USA",),
  orcid: "0009-0007-5367-8615",
  email: "christopherhamiltonresearch@gmail.com",
  date: "December 17, 2026 (v1.1.0; first released December 9, 2026)",
  doi: "10.5281/zenodo.25332265",
  concept_doi: "10.5281/zenodo.25052800",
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
    Bench light-safety tests of ophthalmic instruments evaluate selected reference states, such as a modeled adult eye with a 17.0 mm focal length. Clinical use covers continuous ranges of eye length, power, angular subtense, and duration. We prove in Lean 4 that single-band thermal and photochemical hazard ratios stay at or below 1 over a whole operating box if and only if they do so at one worst-case corner. At equal corneal power and subtense, a modeled 14.5 mm short eye has about #R(data, "ped_amp_pct")% higher retinal irradiance and a #R(data, "ped_th_amp_pct")% higher thermal ratio than a modeled 17.0 mm eye. Shrinking a uniform circular spot from 50 to 1.5 mrad at fixed power multiplies the two ratios by about #R(data, "stall_50_th") and #R(data, "stall_50_ph"). Bridge theorems carry these results to proof artifacts emitted by FormalGen. Numerical studies then test the models. The best of #R(data, "box_halton_n") quasi-random samples falls #R(data, "box_Hth_gap_pct")% (thermal) and #R(data, "box_Hph_gap_pct")% (photochemical) below the proved corner. Ray tracing through a 3.0 mm pupil lowers the root-mean-square-area irradiance amplification from #R(data, "ped_amp_exact") to #R(data, "jax_finite_rms_amp"), whereas the central-core ratio rises to #R(data, "jax_core_irrad_amp"). In a four-layer bio-heat model, peak heating at a fixed ratio of power to spot diameter varies by only ±#R(data, "bio_eqH_dev_pct")% from 25 to 250 µm. For one repeated low-level red-light scenario (0.60 mW, 5.0 mrad), the modeled steady temperature rise is #R(data, "bio_rlrl_ped_ratio") times larger in the modeled 14.5 mm eye. The hazard ceilings are illustrative inputs, not limits from ISO 15004-2 or ANSI Z80.36. The study provides neither regulatory clearance nor clinical safety validation, which require calibrated bench testing under licensed standards.
  ],
)

= Introduction

Repeated low-level red-light (RLRL) therapy delivers light near 650 nm for 180 s, twice daily, and has slowed axial elongation in children with myopia @jiang2022. Its retinal safety is under scrutiny. A published case report describes bilateral outer-retinal and ellipsoid-zone disruption after RLRL laser exposure @liu2023. Independent radiometry by #cite(<ostrin2024>, form: "prose") found that commercial RLRL instruments can approach or exceed ANSI Z136.1 maximum permissible exposure (MPE) limits during 180 s of viewing. That study assessed both thermal and photochemical limits. Under the ICNIRP and ANSI frameworks, retinal photochemical limits mainly govern short wavelengths (400 to 600 nm), whereas thermal limits govern at 650 nm.

The same exposure questions arise for retinal imagers, scanning laser ophthalmoscopes (SLOs), optical coherence tomographers (OCTs), and photobiomodulation devices. ISO 15004-2 @iso15004, ANSI Z80.36 @ansiz8036, the ICNIRP guidelines @icnirp2013, and the analysis of ophthalmic exposure limits by #cite(<delori2007>, form: "prose") provide the main frameworks.

These frameworks define reference configurations, such as a modeled adult eye with a focal length of 17.0 mm, and worst-case bench protocols. Clinical use is continuous. Output power drifts, source subtense has a tolerance, durations vary, and a scanning mirror can stall. Eyes also differ in length: here we compare modeled focal lengths of 14.5 mm (short-eye reference) and 17.0 mm (adult reference). Within the paraxial model at equal intraocular power and angular subtense, a longer modeled focal length yields _lower_ geometric irradiance than this shorter reference case. Computational audits often sample such ranges at discrete points, which leaves the space between the points unchecked.

We replace sampling with proof where the model allows it. Using Lean 4.12.0 and unmodified upstream FormalGen @marom2026, we prove that compliance over a whole continuous operating box reduces to one corner, and we measure how far a large sample falls short of that corner. Our numerical box spans focal lengths from 14.5 to 19.0 mm. Independent ray tracing and a layered bio-heat solver then test the geometric and thermal assumptions, including the dependence of retinal thermal limits on spot size that safety standards express through the extended-source factor $C_E$. @fig:exposure previews the red-light scenarios and the sampling shortfall relative to the proved worst-case corner.

#figure(
  image("figures/fig1_exposure_box.pdf", width: 100%),
  caption: [Exposure audits with illustrative ceilings. (a) Thermal hazard ratio for five 650 nm, 180 s scenarios in an adult eye (17.0 mm) and a short eye (14.5 mm), with $tau_"oc" = 0.85$ and $K_"th" =$ #R(data, "rlrl_Kth_ref")~W/m. Labels give corneal power and angular subtense. The dashed line marks $H_"th" = 1$, which is not a regulatory limit. (b) Largest hazard ratio among #R(data, "box_halton_n") Halton samples as a share of the proved worst-case corner. The samples miss #R(data, "box_Hth_gap_pct")% of the thermal and #R(data, "box_Hph_gap_pct")% of the photochemical maximum.],
) <fig:exposure>

= Formal Exposure Model

== FormalGen Artifacts

The static model maps corneal power $Phi_0$, focal length $f_"eye"$, full angular subtense $alpha$, duration $t$, and a thermal weight $w_t$ to two hazard ratios. With ocular transmittance $tau_"oc"$, the intraocular power, spot diameter, and retinal irradiance are

$ Phi_"eye" = tau_"oc" Phi_0, quad d_"ret" = f_"eye" alpha, quad E_"ret" = (4 Phi_"eye") / (pi d_"ret"^2), $

and the thermal and photochemical ratios are

$ H_"th" = (Phi_"eye" w_t) / (K_"th" d_"ret"), quad H_"ph" = (E_"ret" t) / Q_"lim". $

The thermal ratio is diameter-cooled: it depends on power per diameter, not power per area. The ceilings $K_"th"$ (W/m) and $Q_"lim"$ (J/m²) are parameters, not values from a licensed standard. All quantities use SI units. The formulas do not depend on wavelength. We apply $H_"ph"$ to short-wavelength sources (400 to 600 nm) and $H_"th"$ to red light.

The dynamic model is the lumped bio-heat equation of #cite(<pennes1948>, form: "prose") for a retinal temperature rise $Delta T(t)$, with heat capacity $C_"th"$, conductance $G_"perf"$, and absorbed power $P_"abs"$:

$ (dif Delta T) / (dif t) = (P_"abs" - G_"perf" Delta T) / C_"th", quad
  theta = P_"abs" / G_"perf" - Delta T, quad
  (dif theta) / (dif t) = -G_"perf" / C_"th" theta. $

The affine map from $Delta T$ to $theta$ turns heating toward a steady state into pure exponential decay.

Unmodified upstream FormalGen (commit `84c9d2a5`, Apache-2.0) accepts both models under Lean 4.12.0 with Mathlib. The static artifact (`static_maps`) contains #R(data, "fg_static_theorems") theorems and audits the axioms of #R(data, "fg_static_axioms_audited") declarations. The dynamic artifact (`continuous_chain`) contains #R(data, "fg_dyn_theorems") theorems and audits #R(data, "fg_dyn_axioms_audited") declarations. Both contain no `sorry` and use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The static theorems cover definedness, domain preservation, nonempty domains, unit consistency, and equality with a frozen reference formula. The dynamic artifact adds a certified forward trajectory map carrying solutions in the source domain $-0.1 < Delta T < 20$ K (which contains the starting value $Delta T(0) = 0$) onto their image in the declared target domain $(-25, 105)$ K (an exact conjugacy onto its image rather than onto the entire target interval). Two of its theorems (`defined_field_1` and `defined_field_3`) state only `True`, because the corresponding expressions contain no division. None of these theorems bounds a clinical risk.

== Whole-Box Theorems

The library module `OptoFormalWave2.LightSafety` proves #R(data, "wave2_light_theorems") theorems about the exposure equations. The module `Projects.P04` adds #R(data, "bridge_p04_theorems") bridges that state the corresponding results for FormalGen's emitted `Candidate` maps and dynamic domain. It imports both artifacts through namespace wrappers whose text transformation is checked by SHA-256. A separate file, `Projects/P04Audit.lean`, audits the axioms of all #R(data, "total_custom_theorems") theorems. @tbl:theorems states them.

#figure(
  table(
    columns: (2.65in, 1fr),
    align: left + top,
    toprule,
    table.header([*Lean theorem*], [*Proved statement*]),
    midrule,
    [`bridge_p04_static_candidate_matches_wave2`],
    [If FormalGen's circle constant $pi_c$ equals $pi$, its emitted outputs are exactly the library ratios $H_"ph"$ and $H_"th"$ with $Phi_"eye" = tau_"oc" Phi_0$.],
    [`whole_box_thermal_safety_iff`],
    [$H_"th" <= 1$ on all of $[Phi_"lo", Phi_"hi"] times [f_"lo", f_"hi"] times [alpha_"lo", alpha_"hi"] times [w_"lo", w_"hi"]$ if and only if $H_"th" <= 1$ at $(Phi_"hi", f_"lo", alpha_"lo", w_"hi")$.],
    [`whole_box_photochemical_safety_iff`],
    [$H_"ph" <= 1$ on all of $[Phi_"lo", Phi_"hi"] times [f_"lo", f_"hi"] times [alpha_"lo", alpha_"hi"] times [t_"lo", t_"hi"]$ if and only if $H_"ph" <= 1$ at $(Phi_"hi", f_"lo", alpha_"lo", t_"hi")$.],
    [`bridge_p04_whole_box_safety_iff`],
    [Both emitted ratios are at most 1 on the five-coordinate box in $(Phi_0, f_"eye", alpha, t, w_t)$ if and only if both are at most 1 at $(Phi_(0,"hi"), f_"lo", alpha_"lo", t_"hi", w_"hi")$. Requires $pi_c = pi$ and $tau_"oc" > 0$.],
    [`pediatric_irradiance_amplification`],
    [For $0 < f_c < f_a$ at equal $Phi_"eye" > 0$ and $alpha > 0$, the ratio $E_"ret" (f_c) \/ E_"ret" (f_a)$ equals $(f_a \/ f_c)^2$ and exceeds 1.],
    [`pediatric_14p5_vs_17p0_witness`],
    [$(17.0 \/ 14.5)^2 > 1.37$.],
    [`bridge_p04_pediatric_hazard_amplification`],
    [Going from $f_a$ to $f_c < f_a$ multiplies the emitted $H_"ph"$ by $(f_a \/ f_c)^2$ and the emitted $H_"th"$ by $f_a \/ f_c$. Requires $pi_c = pi$ and $tau_"oc" > 0$.],
    [`scan_stall_hazard_amplification` \ `bridge_p04_scan_stall_candidate`],
    [Going from $alpha_"scan"$ to $alpha_"stall" < alpha_"scan"$ with all else fixed multiplies $H_"th"$ by $alpha_"scan" \/ alpha_"stall"$ and $H_"ph"$ by $(alpha_"scan" \/ alpha_"stall")^2$. The bridge requires $pi_c = pi$ and $tau_"oc" > 0$.],
    [`pennesTempRise_hasDerivAt` \ `pennesTempRise_unique`],
    [$Delta T(t) = (P_"abs" \/ G_"perf")(1 - e^(-(G_"perf" \/ C_"th") t))$ solves the lumped equation. It is the only function with $Delta T(0) = 0$ that solves the equation at every real $t$.],
    [`pennesTempRise_bounded_mono`],
    [For $P_"abs" >= 0$, the solution is nondecreasing, and $0 <= Delta T(t) <= P_"abs" \/ G_"perf"$ for $t >= 0$.],
    [`bridge_p04_dyn_conjugacy_matches_wave2`],
    [Along this solution, FormalGen's emitted map gives $theta(t) = (P_"abs" \/ G_"perf") e^(-(G_"perf" \/ C_"th") t)$.],
    [`bridge_p04_trajectory_in_dyn_domain`],
    [If $P_"abs" \/ G_"perf" < 20$ K, the solution stays in FormalGen's dynamic domain for every $t >= 0$, including $t = 0$. Requires $C_"th" in [10^(-5), 0.1]$ J/K, $G_"perf" in [10^(-4), 0.1]$ W/K, and $P_"abs" in [10^(-6), 0.01]$ W.],
    bottomrule,
  ),
  caption: [Machine-checked light-safety and bio-heat theorems (Lean 4.12.0). Names that begin with `bridge` belong to `Projects.P04`, and all others belong to `OptoFormalWave2`. Ceilings, focal lengths, subtenses, $C_"th"$, and $G_"perf"$ are positive. Lower box limits for power, duration, and weight may be zero. The scaling theorems also require power, duration, and weight to be positive where they appear. Every proof uses standard axioms only and contains no `sorry`.],
) <tbl:theorems>

The whole-box theorems are equivalences, so the corner is neither too strict nor too lenient for the stated model. They hold at every interior and boundary point because both ratios decrease with focal length and subtense and increase with power, while $H_"th"$ increases with thermal weight $w_t$ (independent of duration $t$) and $H_"ph"$ increases with duration $t$ (independent of $w_t$). The theorems are stated at the threshold 1. Applying them with rescaled ceilings shows that the corner value is the largest value in the box. That step is elementary and is not a separate Lean theorem. For the lumped equation, the uniqueness proof follows from the mean value theorem. No bridge uses it, because the trajectory bridge needs only the bounds.

Two modeling choices limit the thermal theorem. The weight $w_t$ is an independent coordinate, and Lean does not relate it to the duration $t$. The shorter eye also changes only $d_"ret"$ in this model. Transmittance, pupil size, and optical quality stay fixed.

= Exposure Audits

== Sampling Blind Spot

How much would an audit miss if it sampled the box instead of using the corner? We drew #R(data, "box_halton_n") deterministic Halton points from a box with $Phi_"eye" in [0.05, 1.2]$ mW, $f_"eye" in [14.5, 19.0]$ mm, $alpha in [1.5, 100]$ mrad, and either $w_t in [1, 4]$ or $t in [10, 180]$ s. These are two four-dimensional projections that match the separate thermal and photochemical theorems. They share one point set, with the fourth coordinate scaled to $w_t$ or $t$. The photochemical box represents short-wavelength SLO, fundus, and slit-lamp sources, not 650 nm RLRL light. The ceilings are $K_"th" =$ #R(data, "rlrl_Kth_ref")~W/m and $Q_"lim" =$ #R(data, "rlrl_Q_ref_J_cm2")~J/cm².

The largest sampled $H_"th"$ is #R(data, "box_Hth_halton"), against #R(data, "box_Hth_corner") at the corner, a shortfall of #R(data, "box_Hth_gap_pct")%. The largest sampled $H_"ph"$ is #R(data, "box_Hph_halton"), against #R(data, "box_Hph_corner"), a shortfall of #R(data, "box_Hph_gap_pct")% (@fig:exposure(b)). The sample misses the maximum because interior points never reach the corner. A test of all 16 box vertices would find it. The theorem shows that one vertex is enough and that no interior point is worse.

A continuous optimizer gives an independent check. L-BFGS-B with #R(data, "box_lbfgs_n") random starts per hazard finds no value above the corner. The largest excess over the corner value, in samples or optimizer runs, is #sci(R(data, "box_max_excess")) in double precision (gate #pow10(limits.box_4d_adversarial_excess_max)).

== Red-Light Scenarios

@fig:exposure(a) and @tbl:rlrl compare five RLRL scenarios in the two eyes. Each uses 650 nm light for 180 s, $tau_"oc" = 0.85$, and $w_t = 1$. The reference ceiling of #R(data, "rlrl_Kth_ref")~W/m corresponds to about 0.38 mW of intraocular power in a 25.5 µm spot, the size of a 1.5 mrad source in the adult eye. We chose it as an illustrative value on the scale of the open literature. It does not come from a licensed ISO or ANSI table.

#let th_ratio = R(data, "ped_th_amp_exact")
#let irr_ratio = R(data, "ped_amp_exact")
#figure(
  table(
    columns: (1.5fr, 1fr, 1fr, 1fr, 1fr),
    align: (left, center, center, center, center),
    toprule,
    table.header(
      [*Corneal power, subtense*], [*Adult $H_"th"$*], [*Short-eye $H_"th"$*], [*$H_"th"$ ratio*], [*$E_"ret"$ ratio*],
    ),
    midrule,
    [0.20 mW, 5.0 mrad (extended)], R(data, "rlrl_0p2_5_adult_Hth"), R(data, "rlrl_0p2_5_ped_Hth"), th_ratio, irr_ratio,
    [0.60 mW, 5.0 mrad (extended)], R(data, "rlrl_0p6_5_adult_Hth"), R(data, "rlrl_0p6_5_ped_Hth"), th_ratio, irr_ratio,
    [1.20 mW, 5.0 mrad (extended)], R(data, "rlrl_1p2_5_adult_Hth"), R(data, "rlrl_1p2_5_ped_Hth"), th_ratio, irr_ratio,
    [0.60 mW, 1.5 mrad (compact)], R(data, "rlrl_0p6_1p5_adult_Hth"), R(data, "rlrl_0p6_1p5_ped_Hth"), th_ratio, irr_ratio,
    [1.20 mW, 1.5 mrad (compact)], R(data, "rlrl_1p2_1p5_adult_Hth"), R(data, "rlrl_1p2_1p5_ped_Hth"), th_ratio, irr_ratio,
    bottomrule,
  ),
  caption: [Parametric red-light audit of a short eye (14.5 mm) and an adult eye (17.0 mm) at 650 nm for 180 s, with $tau_"oc" = 0.85$ and an illustrative ceiling of #R(data, "rlrl_Kth_ref")~W/m. Both ratio columns divide the short-eye value by the adult value. They depend only on focal length, so they are the same in every row. Computed from unrounded values.],
) <tbl:rlrl>

At 0.60 mW and 5.0 mrad, retinal irradiance rises from #R(data, "rlrl_0p6_5_adult_E")~mW/cm² in the adult eye to #R(data, "rlrl_0p6_5_ped_E")~mW/cm² in the short eye, yet $H_"th"$ stays below 1 in both. Compact 1.5 mrad spots cross the illustrative ceiling at 0.60 and 1.20 mW. Their ratios are #R(data, "rlrl_0p6_1p5_adult_Hth") and #R(data, "rlrl_1p2_1p5_adult_Hth") in the adult eye, and #R(data, "rlrl_0p6_1p5_ped_Hth") and #R(data, "rlrl_1p2_1p5_ped_Hth") in the short eye. This pattern agrees qualitatively with the measurements of #cite(<ostrin2024>, form: "prose"). It is not a quantitative comparison, because the ceiling is not an MPE.

== Subtense Collapse

The collapse theorem compares two uniform circular spots at fixed intraocular power, duration, and thermal weight. Shrinking the subtense to 1.5 mrad multiplies $H_"th"$ and $H_"ph"$ by about #R(data, "stall_20_th") and #R(data, "stall_20_ph") from 20 mrad, by #R(data, "stall_50_th") and #R(data, "stall_50_ph") from 50 mrad, and by #R(data, "stall_100_th") and #R(data, "stall_100_ph") from 100 mrad.

These factors are conditional on the circular footprint. They do not describe a stalled scanner in general. For example, a 1.5 mrad spot that sweeps uniformly along a 50 mrad line illuminates the field center for a fraction $1.5 \/ 50$ of the time. Stalling it raises the local dose by a factor of about #R(data, "stall_50_th"), not #R(data, "stall_50_ph"). Assigning a fault factor to a real instrument requires its measured dwell duty cycle and beam footprint.

= Independent Physics Checks

All numerical checks run offline against tolerances declared in `evidence/expected.json` or in the study code.

== Reduced-Eye Ray Trace

The law $d_"ret" = f_"eye" alpha$ is paraxial. To test it, we trace rays with the exact vector form of Snell's law in double-precision JAX. The model eye has one spherical cornea with refractive index $n = 1.336$ and radius $R_c = (n - 1) f_"eye"$ (4.872 mm in the short eye, 5.712 mm in the adult eye). The retina is a plane at the paraxial focus, $n f_"eye"$. Three tests address different questions.

+ *Does the code refract?* An on-axis collimated beam of 50 µm radius narrows at the retina by factors of about #R(data, "jax_snell_focus_comp_ped") (short eye) and #R(data, "jax_snell_focus_comp_adult") (adult eye), relative to unrefracted straight rays. The gate is 1000. This test is needed because the chief rays of the next test pass through the nodal point without bending.
+ *Is the geometry right?* At $alpha = 10$ mrad, the nodal chief rays give an irradiance ratio of #R(data, "jax_chief_amp"), equal to $(17.0 \/ 14.5)^2 approx$ #R(data, "ped_amp_exact") (diameter ratio #R(data, "ped_th_amp_exact")) with a relative error of #sci(R(data, "jax_chief_rel_err")). This is a regression check on the geometry, not independent evidence for the paraxial law.
+ *What does a real pupil change?* We trace #R(data, "jax_n_rays") rays per eye through a 3.0 mm pupil. The shorter eye has a steeper cornea and more spherical aberration, which enlarges its blur. The amplification computed from root-mean-square spot area falls by #R(data, "jax_finite_softening_pct")% to #R(data, "jax_finite_rms_amp"). In the central core, within a quarter of the paraxial spot radius, it is #R(data, "jax_core_irrad_amp"), slightly above the paraxial value.

The paraxial factor $(f_a \/ f_c)^2$ is therefore a clean geometric baseline. Irradiance in a real eye also depends on ocular aberrations and pupil diameter, and an aberrated eye can exceed the baseline locally.

== Lumped Heat Equation

Two integrators check the closed-form solution `pennesTempRise` over 10 s for a case with a 2.0 K steady rise and a 1 s time constant. Fourth-order Runge-Kutta (JAX, 400, 800, and 1600 steps) has a largest error of about #sci(R(data, "ode_rk4_max_all_err"))~K over all three grids (gate #pow10(limits.pennes_rk4_max_err_K_max)~K) and about #sci(R(data, "ode_rk4_1600_err"))~K on the finest. Halving the step from 1/800 to 1/1600 of the interval reduces the error by a factor of #R(data, "ode_rk4_ratio"), as expected for fourth order. SciPy's `DOP853` agrees within about #sci(R(data, "ode_scipy_err"))~K (gate #pow10(limits.pennes_scipy_err_K_max)~K).

This agreement validates the arithmetic, not the physics. A model with one compartment has no spatial dimension, so it cannot explain _why_ retinal thermal limits depend on spot diameter.

== Layered Bio-Heat Solver

To study spot size, we built a steady-state, axisymmetric finite-volume solver for the Pennes equation in $(r, z)$. It resolves four layers:

- neural retina and anterior vitreous, 0 to 300 µm;
- retinal pigment epithelium (RPE), 300 to 310 µm, where Beer-Lambert absorption with $mu_"RPE" = -ln(0.5) \/ (10 space "µm") approx 0.0693 space "µm"^(-1)$, integrated exactly over each cell, removes 50% of the light;
- perfused choroid, 310 to 560 µm, with a low baseline perfusion $rho_b c_b omega_b =$ 40,000 W/(m³·K);
- sclera, 560 to 1260 µm.

All layers share one conductivity, $k = 0.60$ W/(m·K). They differ only in absorption and perfusion. The half of the light that passes the RPE deposits no heat in the model. The outer boundaries, at 3000 µm radius and at both axial ends, are held at body temperature. The illumination is a uniform disk.

@tbl:mesh reports grid convergence for the reference case, a 100 µm spot at 1000 W/m². Each refinement halves every cell in both directions, and the graded grids align with the layer interfaces. Following #cite(<celik2008>, form: "prose"), the fine-grid convergence index (GCI) is #R(data, "bio_gci_fine_pct")%. The observed order is #R(data, "bio_p_obs"), below the formal order of 2. Choroidal perfusion removes #R(data, "bio_perf_sink_pct")% of the heat in this case.

#figure(
  table(
    columns: (1.6fr, 1fr, 1.6fr, 1fr),
    align: (left, center, left, center),
    toprule,
    table.header([*Peak rise, 100 µm spot*], [*mK*], [*Convergence measure*], [*Value*]),
    midrule,
    [Coarse grid, 20×20], R(data, "bio_f3_mK"), [Observed order $p$], R(data, "bio_p_obs"),
    [Middle grid, 40×40], R(data, "bio_f2_mK"), [Fine-grid GCI (%)], R(data, "bio_gci_fine_pct"),
    [Fine grid, 80×80], R(data, "bio_f1_mK"), [Middle-grid GCI (%)], R(data, "bio_gci_mid_pct"),
    [Richardson extrapolate], R(data, "bio_fext_mK"), [Asymptotic ratio], R(data, "bio_asym_ratio"),
    bottomrule,
  ),
  caption: [Three-grid convergence of the steady peak temperature rise at 1000 W/m² with uniform refinement ratio 2. The GCI gate is #fixed(100 * limits.bioheat_2d_gci_fine_rel_max, 1)% on the fine grid. Because the ratio uses the observed order, it equals the fine-grid value divided by the middle-grid value and adds no independent evidence of convergence.],
) <tbl:mesh>

The discrete energy balance closes to a relative residual of about #sci(R(data, "bio_energy_imb")), the largest value over the three grids and both spot-size sweeps below (gate #pow10(limits.bioheat_2d_energy_balance_rel_max)). We tested grid convergence only at 100 µm. All sweeps use the 80×80 grid.

== Spot-Size Scaling

*Fixed irradiance.* At 1000 W/m², enlarging the spot from 25 to 250 µm raises the peak from #R(data, "bio_T_25_mK") to #R(data, "bio_T_250_mK")~mK, a factor of #R(data, "bio_ratio_250_25") (@fig:bioheat(a)). Larger spots cool less effectively at their center because heat must travel farther sideways. This lateral conduction is the physical origin of extended-source scaling, which standards express through $C_E$. For a thin disk in an infinite medium, the center rise is $q d \/ (4 k)$, where $q$ is the absorbed flux and $d$ the diameter @carslaw1959. The solver follows this trend but lies #gap_E(25)%, #gap_E(100)%, and #gap_E(250)% below it at 25, 100, and 250 µm, and #gap_E(1000)% below it at 1000 µm.

At 1000 µm, the peak reaches #R(data, "bio_T_1000_mK")~mK, only #R(data, "bio_ratio_1000_25") times the 25 µm value. Axial conduction to the fixed-temperature boundaries limits further growth. This saturation resembles the transition toward $alpha_"max"$ in laser safety standards, but its position depends on the assumed boundaries, and we did not vary the domain size. Perfusion plays little part here. Removing it changes the 1000 µm peak by #R(data, "bio_perf_1000_delta_pct")%. Physiological submacular perfusion is roughly an order of magnitude higher, about $5 times 10^5$ to $9 times 10^5$ W/(m³·K). This range is an estimate that we have not tied to a primary source, and we did not simulate it. Higher perfusion would lower the large-spot temperatures further, so the baseline is conservative in this respect.

#figure(
  image("figures/fig2_bioheat.pdf", width: 100%),
  caption: [Steady peak temperature rise in the layered bio-heat model. (a) Fixed irradiance of 1000 W/m². Heating grows with spot diameter and falls below the infinite-medium disk law $q d \/ (4 k)$, most strongly at 1000 µm. (b) Fixed ratio $Phi_"eye" \/ d_"ret" = 2.5$ W/m, which holds $H_"th"$ constant. The dashed line and band mark the mean over 25 to 250 µm (#R(data, "bio_eqH_mean_K")~K) and the largest deviation from it (±#R(data, "bio_eqH_dev_pct")%). (c) Grid refinement for the 100 µm spot in (a). The dashed line is the Richardson extrapolate in mK. The fine-grid GCI is #R(data, "bio_gci_fine_pct")%.],
) <fig:bioheat>

*Fixed power per diameter.* The ratio $H_"th"$ assumes that heating depends on $Phi_"eye" \/ d_"ret"$ alone. At 2.5 W/m, the peak rise is #R(data, "bio_eqH_25_K"), #R(data, "bio_eqH_50_K"), #R(data, "bio_eqH_100_K"), and #R(data, "bio_eqH_250_K")~K at 25, 50, 100, and 250 µm (@fig:bioheat(b)). The mean is #R(data, "bio_eqH_mean_K")~K, and no value departs from it by more than about #R(data, "bio_eqH_dev_pct")%, although irradiance and power each change by a factor of #R(data, "bio_eqH_irrad_span"). At 1000 µm the rise falls to #R(data, "bio_eqH_1000_K")~K, so a fixed $H_"th"$ overstates the heating of large spots in this model. The heat equation is linear, so this sweep is a rescaling of the first one. It tests the diameter scaling of $H_"th"$, but it is not a second independent experiment.

*Short eye.* At 0.60 mW and 5.0 mrad, the solver gives a steady-state rise of #R(data, "bio_rlrl_ped_K")~K in the modeled 14.5 mm eye and #R(data, "bio_rlrl_adult_K")~K in the modeled 17.0 mm eye. Their ratio, #R(data, "bio_rlrl_ped_ratio"), is close to the thermal scaling factor proved in Lean, $17.0 \/ 14.5 approx$ #R(data, "ped_th_amp_exact"). Because the steady-state solver includes neither a thermal injury threshold nor an exposure-history or repeated-session endpoint, it does not determine a clinical safety margin for twice-daily 180 s exposure. Compact spots (@tbl:rlrl) or higher RPE melanin absorption would increase modeled heating; the steady-state solver already holds the illuminated disk stationary with no eye-motion input, so the effect of fixational eye movement is untested here, and we did not simulate those cases.

= Scope and Limits

@tbl:scope separates what is proved, what is checked numerically, and what still needs bench or clinical validation.

#figure(
  table(
    columns: (1.35in, 1fr),
    align: left + top,
    toprule,
    table.header([*Evidence layer*], [*Scope and status in this study*]),
    midrule,
    [Mathematically proved \ (Lean 4.12.0)],
    [Worst-case corner equivalence for thermal and photochemical ratios, short-eye scaling ($(f_a \/ f_c)^2$ for irradiance and $H_"ph"$, $f_a \/ f_c$ for $H_"th"$), conditional scaling for circular spot collapse, and the unique, bounded solution of the lumped equation. Bridges carry the ratios and the trajectory to FormalGen's emitted objects. The results cover separable single-band models only. Non-monotonic spectral action curves and pulse-train additivity require multi-band analysis.],
    [Numerically checked \ (JAX, SciPy, and the bio-heat solver)],
    [Ray trace through a 3.0 mm pupil (#R(data, "jax_n_rays") rays per eye; RMS-area amplification reduced by #R(data, "jax_finite_softening_pct")% to #R(data, "jax_finite_rms_amp"), central-core ratio #R(data, "jax_core_irrad_amp")), Halton shortfalls of #R(data, "box_Hth_gap_pct")% and #R(data, "box_Hph_gap_pct")%, #R(data, "box_lbfgs_n")-start optimization with no excess over the corner, lumped solution errors below #pow10(limits.pennes_rk4_max_err_K_max)~K, and bio-heat scaling with a fine-grid GCI of #R(data, "bio_gci_fine_pct")% and a short-eye temperature ratio of #R(data, "bio_rlrl_ped_ratio").],
    [Requires bench or clinical validation],
    [Tissue properties, real beam profiles, RPE melanin variation across individuals and ethnicities, pupil constriction, and fixational eye motion, all of which change retinal heating in vivo. Device qualification requires calibrated spectroradiometric bench testing under licensed standards.],
    bottomrule,
  ),
  caption: [Separation of proved mathematics, numerical checks, and physical or clinical assumptions that this study does not validate.],
) <tbl:scope>

*No compliance claim.* This preprint is not regulatory clearance or clinical safety validation. It reproduces no table limits from the copyrighted standards ISO 15004-2:2024 and ANSI Z80.36:2021. Every ceiling is a parameter, and a ratio above or below 1 in this paper says nothing about the compliance of a real device.

*Heat model.* The solver assumes uniform conductivity, a uniform disk of light, a fixed 50% absorption confined to the RPE, and a steady state. Its low perfusion makes large-spot temperatures conservative. Its omission of heating by transmitted light does not. The net direction of these errors is unknown.

*Verified code.* The Lean theorems concern real-valued equations. The Python study code and the demonstration script are tested but not formally verified.

*Gate history.* All #receipt.checks.len() recorded checks pass. They comprise 11 numerical gates, two FormalGen acceptance checks, and one audit of axioms and wrappers. The tolerances were fixed in a file that the study reads, but no independent timestamp shows that they preceded the first run. An internal adversarial review first blocked the work on five issues. We then added the focusing test, replaced a uniform heat source with Beer-Lambert absorption, derived the fixed-ratio statistics from the raw sweep, applied the error gate to every Runge-Kutta grid, and restated the stall factors as conditional. We also widened the subtense range to 100 mrad. The study was replayed afterward, and the review record in the release gives a final verdict of approved. One provenance note applies to that preserved review record: `review/adversarial_review_receipt.json` summarizes the bio-heat energy residual as $lt.eq 10^(-13)$, whereas `evidence/receipt.json` and `evidence/results.json` record #sci(R(data, "bio_energy_imb")) (on replay, approximately $1.08926 times 10^(-13)$ across the 15 solves, well within the #pow10(limits.bioheat_2d_energy_balance_rel_max) gate).

= Conclusion and Discussion

Within a separable single-band model, light-safety compliance over a continuous range of eyes, powers, subtenses, and durations is decided at one corner: highest power, shortest eye, smallest subtense, longest duration, and largest thermal weight. One evaluation replaces a search over many combinations. The Halton audit shows what such a search can miss, because even a large sample fell well short of the worst case and gave no sign of it.

The short eye matters, but less for heating than for irradiance. Moving from 17.0 to 14.5 mm raises irradiance by about #R(data, "ped_amp_pct")% and the thermal ratio by only #R(data, "ped_th_amp_pct")%, because a smaller spot also loses heat more easily. The bio-heat solver supports this weaker scaling for small spots. Spot size has a larger effect. In the scenarios studied here, tightening the source from 5.0 to 1.5 mrad raises $H_"th"$ more than three times, well beyond the effect of eye length. Bench protocols for pediatric red-light devices should therefore measure the source subtense and its tolerance, not only the total power.

The same reasoning suggests where a formal corner argument would fail. It relies on ratios that are monotonic in each variable. Wavelength-dependent action spectra, pulse trains, and combined faults can break that property, and each would need its own theorem or a validated search.

The next step is a bench test. We propose calibrated spectroradiometry of a red-light source on model eyes of 14.5 and 17.0 mm focal length, with measured beam profiles at several subtenses and limits taken from the licensed standards. Such a test would show whether the geometric scaling survives real optics, and it should precede any clinical use of these results.

= Disclosures and Availability

*Financial disclosures.* The author has no financial interest in any RLRL, SLO, OCT, or clinical imaging manufacturer.

*Commercial disclosures.* The author is developing separate proprietary software for ophthalmic device manufacturers that covers multi-band spectral, pulse-train, and multi-fault verification. That software is not part of this release. The repository also offers a paid engineering verification pack, described in `README.md` and `LICENSE-COMMERCIAL.md`.

*Availability.* Proofs, simulation code, a demonstration script, and receipts are released under Apache-2.0 at #link(repo) and on Zenodo (#doi_link("10.5281/zenodo.25332265")\; concept DOI #doi_link("10.5281/zenodo.25052800")). FormalGen is at #link("https://github.com/lamm-mit/FormalGen").

*Missing build inputs.* The public tree does not contain everything needed to rebuild the proofs or rerun the study. Rebuilding the proofs also requires a Lean project with Mathlib and FormalGen's `Static` and `Dyn` modules. Rerunning the study also requires the replay script (`verify_p04.sh`), the FormalGen model file (`formalgen_p04.py`) and its two driver summaries, and the sandbox runner. The released scripts contain absolute workstation paths, and the worker expects `expected.json` in its own directory. The raw solver output (`sandbox_raw.json`) is not included, so only its digest and the rounded values in `evidence/results.json` are public.

*Reproduction.* The figures (Python 3 with `matplotlib`, `numpy`, and the Liberation Sans font) and this document (Typst 0.15.1) can be regenerated from the repository root:

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
```

The figure script first recomputes the closed-form values, the 50,000-point Halton maxima, and the convergence indices, and it stops if they disagree with the receipts.

*Version history.* Version 1.1.0 revises the text and figures and leaves the proofs, study code, and receipts of v1.0.0 (#doi_link("10.5281/zenodo.25052801")) unchanged. It corrects or clarifies the following points in the v1.0.0 text:

- The thermal corner uses the largest weight $w_"hi"$. The v1.0.0 abstract gave $t_"hi"$ for both hazards. FormalGen's joint bridge covers five coordinates, not four.
- The whole-box theorems are equivalences at the threshold 1. Version 1.0.0 called the corner value a proved supremum without noting the extra rescaling step.
- The short-eye bridge concerns $H_"ph"$ and $H_"th"$. Version 1.0.0 said that it also covers FormalGen's irradiance, which only the library theorem addresses.
- @tbl:theorems now names all #R(data, "total_custom_theorems") theorems and states the condition $pi_c = pi$ and the parameter ranges of the trajectory bridge. The proofs use three standard axioms. Version 1.0.0 also described this as "zero unproved axioms".
- The numerical tolerances were declared in advance of the final replay, but their preregistration cannot be verified. Version 1.0.0 called them preregistered.
- The ray count applies to each eye, the 50 µm focusing beam is a radius, and the energy residual is a maximum over 15 solves that excludes the two RLRL solves.
- The solver lies #gap_E(100)% to #gap_E(1000)% below the disk law at the stored diameters (#gap_50% at 50 µm, from the fixed-ratio sweep). Version 1.0.0 said that it tracks the law closely up to 250 µm. It also described the saturation as reproducing $alpha_"max"$ and the fixed-ratio sweep as direct validation of $H_"th"$.
- The disk law now has a citation @carslaw1959. The physiological perfusion range had no source in v1.0.0 and is now labeled as an unsourced estimate.
- Figure 2 omits the 500 µm points and the 50 µm point at fixed irradiance, which v1.0.0 plotted, because the released receipts do not store them.

The preserved `evidence/receipt.json` comes from an earlier build. Its digests for the PDF (`3a68d58e...`), `results.json` (`e985a30d...`), and the second figure file (`8b31462e...`) differ from the released v1.0.0 files (`6a2c0611...`, `53e5f7a9...`, and `ba4050a2...`). The released `results.json` adds one value that the replay receipt and the released study script lack, the #R(data, "bio_eqH_50_K")~K rise at 50 µm. All other values agree with the receipt. References use author-year Harvard style with clickable DOI and arXiv links; all PubMed identifiers (including verified PMID 34863776 for #cite(<jiang2022>, form: "prose")) are retained as structured metadata in `paper/refs.yml`.

#bibliography("refs.yml", style: "harvard-cite-them-right", title: [References])
