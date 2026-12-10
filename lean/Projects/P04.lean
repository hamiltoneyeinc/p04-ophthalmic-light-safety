import OptoFormalWave2.LightSafety
import Projects.P04StaticCert
import Projects.P04DynCert

namespace Projects.P04

open OptoFormalWave2

/-
Direct bridges to unmodified upstream FormalGen (84c9d2a5) certificates:
  P04StaticFG (static_maps / Static.lean):
    O0: c0 = K_th (W/m), c1 = Q_lim (J/m^2), c2 = pi_c (1), c3 = tau_oc (1)
    O1: c0 = Phi0 (W), c1 = alpha (1), c2 = f_eye (m), c3 = t (s), c4 = w_t (1)
    O3: c0 = H_ph (1), c1 = H_th (1)
  P04DynFG (continuous_chain / Dyn.lean):
    O0: c0 = C_th (J/K), c1 = G_perf (W/K), c2 = P_abs (W)
    O1: c0 = dT (K)
    O2: c0 = theta (K) = P_abs / G_perf - dT
    Generated.obj0.dom x ↔ (-1 / 10 < x 0 ∧ x 0 < 20)
-/

/-- Bridge 1 (Exact Static Hazard Identity on FormalGen Candidate):
    When p.c2 = Real.pi, FormalGen's composed 2-map static_maps Candidate outputs
    identically equal OptoFormalWave2's `photoHazardRatio` and `thermalHazardRatio`. -/
theorem bridge_p04_static_candidate_matches_wave2
    (p : P04StaticFG.LeanStaticComposition.O0) (x : P04StaticFG.LeanStaticComposition.O1)
    (hpi : p.c2 = Real.pi) :
    (P04StaticFG.LeanStaticComposition.Candidate p x).c0 =
      photoHazardRatio p.c1 (p.c3 * x.c0) x.c2 x.c1 x.c3 ∧
    (P04StaticFG.LeanStaticComposition.Candidate p x).c1 =
      thermalHazardRatio p.c0 (p.c3 * x.c0) x.c2 x.c1 x.c4 := by
  dsimp only [P04StaticFG.LeanStaticComposition.Candidate,
    P04StaticFG.LeanStaticComposition.map_0, P04StaticFG.LeanStaticComposition.map_1,
    photoHazardRatio, thermalHazardRatio, retinalIrradiance]
  rw [hpi]
  constructor
  · rfl
  · ring

/-- Bridge 2 (Whole-Box Worst-Case Corner Equivalence Directly on FormalGen's Candidate):
    Over any continuous 4D operating box [Phi0_lo, Phi0_hi] × [f_lo, f_hi] × [α_lo, α_hi] ×
    [t_lo, t_hi] × [w_lo, w_hi], FormalGen's certified thermal and photochemical hazard ratios
    both stay ≤ 1 across ALL infinitely many box points iff both stay ≤ 1 at the single
    worst-case corner (Phi0_hi, f_lo, α_lo, t_hi, w_hi). -/
theorem bridge_p04_whole_box_safety_iff
    (p : P04StaticFG.LeanStaticComposition.O0)
    (Phi0_lo Phi0_hi f_lo f_hi α_lo α_hi t_lo t_hi w_lo w_hi : ℝ)
    (hpi : p.c2 = Real.pi)
    (hK : 0 < p.c0) (hQ : 0 < p.c1) (htau : 0 < p.c3)
    (hPhi0 : 0 ≤ Phi0_lo) (hPhi : Phi0_lo ≤ Phi0_hi)
    (hf0 : 0 < f_lo) (hf : f_lo ≤ f_hi)
    (hα0 : 0 < α_lo) (hα : α_lo ≤ α_hi)
    (ht0 : 0 ≤ t_lo) (ht : t_lo ≤ t_hi)
    (hw0 : 0 ≤ w_lo) (hw : w_lo ≤ w_hi) :
    (∀ x : P04StaticFG.LeanStaticComposition.O1,
      x.c0 ∈ Set.Icc Phi0_lo Phi0_hi → x.c1 ∈ Set.Icc α_lo α_hi →
      x.c2 ∈ Set.Icc f_lo f_hi → x.c3 ∈ Set.Icc t_lo t_hi →
      x.c4 ∈ Set.Icc w_lo w_hi →
      (P04StaticFG.LeanStaticComposition.Candidate p x).c0 ≤ 1 ∧
      (P04StaticFG.LeanStaticComposition.Candidate p x).c1 ≤ 1) ↔
    let x_worst : P04StaticFG.LeanStaticComposition.O1 := ⟨Phi0_hi, α_lo, f_lo, t_hi, w_hi⟩
    (P04StaticFG.LeanStaticComposition.Candidate p x_worst).c0 ≤ 1 ∧
    (P04StaticFG.LeanStaticComposition.Candidate p x_worst).c1 ≤ 1 := by
  dsimp only
  have hPhi_lo_eye : 0 ≤ p.c3 * Phi0_lo := mul_nonneg htau.le hPhi0
  have hPhi_le_eye : p.c3 * Phi0_lo ≤ p.c3 * Phi0_hi := mul_le_mul_of_nonneg_left hPhi htau.le
  constructor
  · intro hall
    exact hall ⟨Phi0_hi, α_lo, f_lo, t_hi, w_hi⟩ ⟨hPhi, le_rfl⟩ ⟨le_rfl, hα⟩ ⟨le_rfl, hf⟩ ⟨ht, le_rfl⟩ ⟨hw, le_rfl⟩
  · rintro ⟨hph_max, hth_max⟩ x h0 h1 h2 h3 h4
    rw [(bridge_p04_static_candidate_matches_wave2 p ⟨Phi0_hi, α_lo, f_lo, t_hi, w_hi⟩ hpi).1] at hph_max
    rw [(bridge_p04_static_candidate_matches_wave2 p ⟨Phi0_hi, α_lo, f_lo, t_hi, w_hi⟩ hpi).2] at hth_max
    rw [(bridge_p04_static_candidate_matches_wave2 p x hpi).1,
        (bridge_p04_static_candidate_matches_wave2 p x hpi).2]
    have hPhi_mem : p.c3 * x.c0 ∈ Set.Icc (p.c3 * Phi0_lo) (p.c3 * Phi0_hi) :=
      ⟨mul_le_mul_of_nonneg_left h0.1 htau.le, mul_le_mul_of_nonneg_left h0.2 htau.le⟩
    constructor
    · exact (whole_box_photochemical_safety_iff p.c1 (p.c3 * Phi0_lo) (p.c3 * Phi0_hi)
        f_lo f_hi α_lo α_hi t_lo t_hi hQ hPhi_lo_eye hPhi_le_eye hf0 hf hα0 hα ht0 ht).2
        hph_max (p.c3 * x.c0) x.c2 x.c1 x.c3 hPhi_mem h2 h1 h3
    · exact (whole_box_thermal_safety_iff p.c0 (p.c3 * Phi0_lo) (p.c3 * Phi0_hi)
        f_lo f_hi α_lo α_hi w_lo w_hi hK hPhi_lo_eye hPhi_le_eye hf0 hf hα0 hα hw0 hw).2
        hth_max (p.c3 * x.c0) x.c2 x.c1 x.c4 hPhi_mem h2 h1 h4

/-- Bridge 3 (Pediatric Focal-Length & Scan-Stall Amplification Directly on FormalGen's Candidate):
    Comparing pediatric focal length f_c < f_a at equal corneal power, subtense, duration, and weight
    amplifies FormalGen's photochemical hazard ratio by exactly (f_a / f_c)^2 and thermal hazard
    ratio by exactly (f_a / f_c). -/
theorem bridge_p04_pediatric_hazard_amplification
    (p : P04StaticFG.LeanStaticComposition.O0)
    (Phi0 α f_c f_a t w : ℝ)
    (hpi : p.c2 = Real.pi)
    (hK : 0 < p.c0) (hQ : 0 < p.c1) (htau : 0 < p.c3)
    (hPhi0 : 0 < Phi0) (hα : 0 < α) (hfc : 0 < f_c) (hfa : f_c < f_a) (ht : 0 < t) (hw : 0 < w) :
    let x_c : P04StaticFG.LeanStaticComposition.O1 := ⟨Phi0, α, f_c, t, w⟩
    let x_a : P04StaticFG.LeanStaticComposition.O1 := ⟨Phi0, α, f_a, t, w⟩
    (P04StaticFG.LeanStaticComposition.Candidate p x_c).c0 /
      (P04StaticFG.LeanStaticComposition.Candidate p x_a).c0 = (f_a / f_c) ^ 2 ∧
    (P04StaticFG.LeanStaticComposition.Candidate p x_c).c1 /
      (P04StaticFG.LeanStaticComposition.Candidate p x_a).c1 = f_a / f_c := by
  dsimp only
  rw [(bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α, f_c, t, w⟩ hpi).1,
      (bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α, f_a, t, w⟩ hpi).1,
      (bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α, f_c, t, w⟩ hpi).2,
      (bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α, f_a, t, w⟩ hpi).2]
  have hpi_pos := Real.pi_pos
  have hfa0 : 0 < f_a := hfc.trans hfa
  constructor
  · unfold photoHazardRatio retinalIrradiance
    field_simp [hpi_pos.ne', hQ.ne', htau.ne', hPhi0.ne', hα.ne', hfc.ne', hfa0.ne', ht.ne']
    ring
  · unfold thermalHazardRatio
    field_simp [hK.ne', htau.ne', hPhi0.ne', hα.ne', hfc.ne', hfa0.ne', hw.ne']
    ring

/-- Bridge 4 (Scan-Stall Amplification Directly on FormalGen's Candidate):
    When a scanning beam stalls from α_scan to α_stall < α_scan, FormalGen's photochemical hazard
    jumps by (α_scan / α_stall)^2 and thermal hazard jumps by α_scan / α_stall. -/
theorem bridge_p04_scan_stall_candidate
    (p : P04StaticFG.LeanStaticComposition.O0)
    (Phi0 α_stall α_scan f t w : ℝ)
    (hpi : p.c2 = Real.pi)
    (hK : 0 < p.c0) (hQ : 0 < p.c1) (htau : 0 < p.c3)
    (hPhi0 : 0 < Phi0) (hαs : 0 < α_stall) (hα : α_stall < α_scan) (hf : 0 < f) (ht : 0 < t) (hw : 0 < w) :
    let x_s : P04StaticFG.LeanStaticComposition.O1 := ⟨Phi0, α_stall, f, t, w⟩
    let x_c : P04StaticFG.LeanStaticComposition.O1 := ⟨Phi0, α_scan, f, t, w⟩
    (P04StaticFG.LeanStaticComposition.Candidate p x_s).c1 /
      (P04StaticFG.LeanStaticComposition.Candidate p x_c).c1 = α_scan / α_stall ∧
    (P04StaticFG.LeanStaticComposition.Candidate p x_s).c0 /
      (P04StaticFG.LeanStaticComposition.Candidate p x_c).c0 = (α_scan / α_stall) ^ 2 := by
  dsimp only
  rw [(bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α_stall, f, t, w⟩ hpi).1,
      (bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α_scan, f, t, w⟩ hpi).1,
      (bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α_stall, f, t, w⟩ hpi).2,
      (bridge_p04_static_candidate_matches_wave2 p ⟨Phi0, α_scan, f, t, w⟩ hpi).2]
  exact scan_stall_hazard_amplification p.c0 p.c1 (p.c3 * Phi0) f α_stall α_scan w t
    hK hQ (mul_pos htau hPhi0) hf hαs hα hw ht

/-- Bridge 5a (All-Time Dynamical Conjugacy Identity on FormalGen Dyn Candidate):
    Evaluating FormalGen's continuous_chain Candidate map along OptoFormalWave2's exact
    Pennes bio-heat trajectory dT(t) = pennesTempRise P_abs G_perf C_th t yields the exact
    exponentially decaying thermal deficit (P_abs / G_perf) * exp(-(G_perf / C_th) * t). -/
theorem bridge_p04_dyn_conjugacy_matches_wave2
    (p : P04DynFG.LeanStaticComposition.O0) (t : ℝ) :
    let x_t : P04DynFG.LeanStaticComposition.O1 := ⟨pennesTempRise p.c2 p.c1 p.c0 t⟩
    (P04DynFG.LeanStaticComposition.Candidate p x_t).c0 =
      (p.c2 / p.c1) * Real.exp (-(p.c1 / p.c0) * t) := by
  dsimp only [P04DynFG.LeanStaticComposition.Candidate, P04DynFG.LeanStaticComposition.map_0,
    pennesTempRise]
  ring

/-- Bridge 5b (Certified Dynamical Domain Membership Across ALL t >= 0, Including t = 0):
    For any valid FormalGen Pennes bio-heat parameters whose steady-state rise P_abs / G_perf < 20 K,
    the entire trajectory t ↦ pennesTempRise p2 p1 p0 t stays strictly inside FormalGen's certified
    Dyn.lean domain (P04DynFG.Generated.obj0 ...).dom for EVERY t ≥ 0, including dT(0) = 0. -/
theorem bridge_p04_trajectory_in_dyn_domain
    (p0 p1 p2 : ℝ)
    (hpp0 : (1 / 100000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 10 : ℝ))
    (hpp1 : (1 / 10000 : ℝ) ≤ p1 ∧ p1 ≤ (1 / 10 : ℝ))
    (hpp2 : (1 / 1000000 : ℝ) ≤ p2 ∧ p2 ≤ (1 / 100 : ℝ))
    (hposp0 : 0 < p0) (hposp1 : 0 < p1) (hposp2 : 0 < p2)
    (hpc0 : p2 > 0) (hpc1 : p1 > 0) (hpc2 : p0 > 0)
    (hTinf : p2 / p1 < 20) :
    ∀ t : ℝ, 0 ≤ t →
      (P04DynFG.Generated.obj0 p0 p1 p2 hpp0 hpp1 hpp2 hposp0 hposp1 hposp2 hpc0 hpc1 hpc2).dom
        (fun _ => pennesTempRise p2 p1 p0 t) := by
  intro t ht
  have hb := (pennesTempRise_bounded_mono p2 p1 p0 hposp2.le hposp1 hposp0).1 t ht
  constructor
  · change (-1 / 10 : ℝ) < pennesTempRise p2 p1 p0 t; linarith [hb.1]
  · change pennesTempRise p2 p1 p0 t < (20 : ℝ); linarith [hb.2]

end Projects.P04
