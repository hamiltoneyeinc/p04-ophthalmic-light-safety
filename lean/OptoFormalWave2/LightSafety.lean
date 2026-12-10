import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic

namespace OptoFormalWave2

noncomputable section

/-- Retinal irradiance (W/m^2) for transmitted intraocular power Φ (W), ocular focal length f (m),
    and full angular subtense α (rad): spot diameter d = f*α, area A = (π/4)*(f*α)^2. -/
def retinalIrradiance (Φ f α : ℝ) : ℝ := 4 * Φ / (Real.pi * (f * α) ^ 2)

/-- Exact pediatric focal-length irradiance amplification identity:
    at equal intraocular power Φ and angular subtense α, a shorter pediatric eye f_c < f_a
    experiences exact amplification (f_a / f_c)^2 > 1. -/
theorem pediatric_irradiance_amplification (Φ f_c f_a α : ℝ)
    (hΦ : 0 < Φ) (hfc : 0 < f_c) (hfa : f_c < f_a) (hα : 0 < α) :
    retinalIrradiance Φ f_c α / retinalIrradiance Φ f_a α = (f_a / f_c) ^ 2 ∧
      1 < retinalIrradiance Φ f_c α / retinalIrradiance Φ f_a α := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hfa0 : 0 < f_a := hfc.trans hfa
  have hrat : retinalIrradiance Φ f_c α / retinalIrradiance Φ f_a α = (f_a / f_c) ^ 2 := by
    unfold retinalIrradiance
    field_simp [hpi.ne', hΦ.ne', hfc.ne', hfa0.ne', hα.ne']
    ring
  refine ⟨hrat, ?_⟩
  rw [hrat]
  have h1 : 1 < f_a / f_c := (one_lt_div hfc).mpr hfa
  nlinarith

/-- Concrete pediatric witness: f_c = 14.5 mm vs adult f_a = 17.0 mm gives > 1.37x irradiance. -/
theorem pediatric_14p5_vs_17p0_witness :
    (137 / 100 : ℝ) < ((170 / 10000 : ℝ) / (145 / 10000 : ℝ)) ^ 2 := by
  norm_num

/-- Extended-source linear-regime thermal hazard ratio:
    with irradiance E_ret = 4Φ/(π f^2 α^2) and thermal irradiance ceiling scaling inversely with
    spot diameter (equivalently linear-in-α C_E = α / α_min in power limits, so E_lim = E0 / (f * α / d_ref)
    or general separable form H_th = Φ * w_t(t) / (K_th * f * α) — note Φ / (f * α) captures 1/d thermal cooling!).
    We formalize both irradiance-based (H_irr = E_ret / E_lim) and diameter-cooled thermal ratio
    H_th(Φ, f, α, w) = Φ * w / (K_th * f * α) where w(t) is nondecreasing in exposure duration t. -/
def thermalHazardRatio (K_th Φ f α w : ℝ) : ℝ := Φ * w / (K_th * f * α)

/-- Cumulative photochemical radiant-exposure hazard ratio H_ph(Φ, f, α, t) = retinalIrradiance(Φ, f, α) * t / Q_lim. -/
def photoHazardRatio (Q_lim Φ f α t : ℝ) : ℝ := retinalIrradiance Φ f α * t / Q_lim

/-- Whole-Box Worst-Case Corner Theorem (Thermal Hazard):
    Over the entire continuous 4D operating box Φ ∈ [Φ_lo, Φ_hi], f ∈ [f_lo, f_hi],
    α ∈ [α_lo, α_hi], w ∈ [w_lo, w_hi] (all positive), thermalHazardRatio <= 1 holds at EVERY
    point in the 4D box if and only if it holds at the single worst-case corner (Φ_hi, f_lo, α_lo, w_hi). -/
theorem whole_box_thermal_safety_iff
    (K_th Φ_lo Φ_hi f_lo f_hi α_lo α_hi w_lo w_hi : ℝ)
    (hK : 0 < K_th) (hΦ0 : 0 ≤ Φ_lo) (hΦ : Φ_lo ≤ Φ_hi)
    (hf0 : 0 < f_lo) (hf : f_lo ≤ f_hi)
    (hα0 : 0 < α_lo) (hα : α_lo ≤ α_hi)
    (hw0 : 0 ≤ w_lo) (hw : w_lo ≤ w_hi) :
    (∀ Φ f α w, Φ ∈ Set.Icc Φ_lo Φ_hi → f ∈ Set.Icc f_lo f_hi →
      α ∈ Set.Icc α_lo α_hi → w ∈ Set.Icc w_lo w_hi →
      thermalHazardRatio K_th Φ f α w ≤ 1) ↔
    thermalHazardRatio K_th Φ_hi f_lo α_lo w_hi ≤ 1 := by
  constructor
  · intro h
    exact h Φ_hi f_lo α_lo w_hi ⟨hΦ, le_rfl⟩ ⟨le_rfl, hf⟩ ⟨le_rfl, hα⟩ ⟨hw, le_rfl⟩
  · intro hmax Φ f α w hΦm hfm hαm hwm
    have hf_pos : 0 < f := lt_of_lt_of_le hf0 hfm.1
    have hnum : Φ * w ≤ Φ_hi * w_hi :=
      mul_le_mul hΦm.2 hwm.2 (hw0.trans hwm.1) (hΦ0.trans hΦ)
    have hden : K_th * f_lo * α_lo ≤ K_th * f * α := by
      have h1 : K_th * f_lo ≤ K_th * f := mul_le_mul_of_nonneg_left hfm.1 hK.le
      exact mul_le_mul h1 hαm.1 hα0.le (mul_nonneg hK.le hf_pos.le)
    have hden0 : 0 < K_th * f_lo * α_lo := by positivity
    have hle : thermalHazardRatio K_th Φ f α w ≤ thermalHazardRatio K_th Φ_hi f_lo α_lo w_hi := by
      unfold thermalHazardRatio
      exact div_le_div (mul_nonneg (hΦ0.trans hΦ) (hw0.trans hw)) hnum hden0 hden
    exact hle.trans hmax

/-- Whole-Box Worst-Case Corner Theorem (Photochemical Retinal Dose Hazard):
    Over the entire continuous 4D operating box Φ ∈ [Φ_lo, Φ_hi], f ∈ [f_lo, f_hi],
    α ∈ [α_lo, α_hi], t ∈ [t_lo, t_hi], photoHazardRatio <= 1 holds at EVERY point in the box
    if and only if it holds at the single worst-case corner (Φ_hi, f_lo, α_lo, t_hi). -/
theorem whole_box_photochemical_safety_iff
    (Q_lim Φ_lo Φ_hi f_lo f_hi α_lo α_hi t_lo t_hi : ℝ)
    (hQ : 0 < Q_lim) (hΦ0 : 0 ≤ Φ_lo) (hΦ : Φ_lo ≤ Φ_hi)
    (hf0 : 0 < f_lo) (hf : f_lo ≤ f_hi)
    (hα0 : 0 < α_lo) (hα : α_lo ≤ α_hi)
    (ht0 : 0 ≤ t_lo) (ht : t_lo ≤ t_hi) :
    (∀ Φ f α t, Φ ∈ Set.Icc Φ_lo Φ_hi → f ∈ Set.Icc f_lo f_hi →
      α ∈ Set.Icc α_lo α_hi → t ∈ Set.Icc t_lo t_hi →
      photoHazardRatio Q_lim Φ f α t ≤ 1) ↔
    photoHazardRatio Q_lim Φ_hi f_lo α_lo t_hi ≤ 1 := by
  constructor
  · intro h
    exact h Φ_hi f_lo α_lo t_hi ⟨hΦ, le_rfl⟩ ⟨le_rfl, hf⟩ ⟨le_rfl, hα⟩ ⟨ht, le_rfl⟩
  · intro hmax Φ f α t hΦm hfm hαm htm
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hfa_le : (f_lo * α_lo) ^ 2 ≤ (f * α) ^ 2 := by
      have h1 : f_lo * α_lo ≤ f * α := mul_le_mul hfm.1 hαm.1 hα0.le (hf0.le.trans hfm.1)
      nlinarith [mul_pos hf0 hα0]
    have hE_le : retinalIrradiance Φ f α ≤ retinalIrradiance Φ_hi f_lo α_lo := by
      unfold retinalIrradiance
      have hnum : 4 * Φ ≤ 4 * Φ_hi := by linarith [hΦm.2]
      have hden0 : 0 < Real.pi * (f_lo * α_lo) ^ 2 := by positivity
      have hden : Real.pi * (f_lo * α_lo) ^ 2 ≤ Real.pi * (f * α) ^ 2 :=
        mul_le_mul_of_nonneg_left hfa_le hpi.le
      exact div_le_div (by linarith [hΦ0, hΦ]) hnum hden0 hden
    have hE_hi_nn : 0 ≤ retinalIrradiance Φ_hi f_lo α_lo := by
      have hΦhi : 0 ≤ Φ_hi := hΦ0.trans hΦ
      unfold retinalIrradiance; positivity
    have hle : photoHazardRatio Q_lim Φ f α t ≤ photoHazardRatio Q_lim Φ_hi f_lo α_lo t_hi := by
      unfold photoHazardRatio
      exact div_le_div_of_nonneg_right (mul_le_mul hE_le htm.2 (ht0.trans htm.1) hE_hi_nn) hQ.le
    exact hle.trans hmax

/-- Scan-Stall Fault Amplification Theorem:
    When a scanning ophthalmic beam stalls from extended subtense α_scan to stationary spot α_stall < α_scan,
    thermal hazard ratio jumps by α_scan / α_stall and photochemical retinal dose jumps by (α_scan / α_stall)^2. -/
theorem scan_stall_hazard_amplification (K_th Q_lim Φ f α_stall α_scan w t : ℝ)
    (hK : 0 < K_th) (hQ : 0 < Q_lim) (hΦ : 0 < Φ) (hf : 0 < f)
    (hαs : 0 < α_stall) (hα : α_stall < α_scan) (hw : 0 < w) (ht : 0 < t) :
    thermalHazardRatio K_th Φ f α_stall w / thermalHazardRatio K_th Φ f α_scan w = α_scan / α_stall ∧
    photoHazardRatio Q_lim Φ f α_stall t / photoHazardRatio Q_lim Φ f α_scan t = (α_scan / α_stall) ^ 2 := by
  have hpi := Real.pi_pos
  have hαc : 0 < α_scan := hαs.trans hα
  constructor
  · unfold thermalHazardRatio
    field_simp [hK.ne', hΦ.ne', hf.ne', hαs.ne', hαc.ne', hw.ne']
    ring
  · unfold photoHazardRatio retinalIrradiance
    field_simp [hpi.ne', hQ.ne', hΦ.ne', hf.ne', hαs.ne', hαc.ne', ht.ne']
    ring

/-- Lumped Pennes-perfusion retinal temperature rise solution: ΔT(t) = (P_abs / G_perf) * (1 - exp(-(G_perf/C_th)*t)). -/
def pennesTempRise (P_abs G_perf C_th t : ℝ) : ℝ :=
  (P_abs / G_perf) * (1 - Real.exp (-(G_perf / C_th) * t))

theorem pennesTempRise_hasDerivAt (P_abs G_perf C_th t : ℝ) (hG : 0 < G_perf) (hC : 0 < C_th) :
    HasDerivAt (pennesTempRise P_abs G_perf C_th)
      ((P_abs - G_perf * pennesTempRise P_abs G_perf C_th t) / C_th) t := by
  have hexp := ((hasDerivAt_id' t).const_mul (-(G_perf / C_th))).exp
  unfold pennesTempRise
  convert (hexp.const_sub 1).const_mul (P_abs / G_perf) using 1
  field_simp [hG.ne', hC.ne']
  ring

theorem pennesTempRise_unique (dT : ℝ → ℝ) (P_abs G_perf C_th : ℝ)
    (hG : 0 < G_perf) (hC : 0 < C_th) (h0 : dT 0 = 0)
    (hd : ∀ t, HasDerivAt dT ((P_abs - G_perf * dT t) / C_th) t) :
    dT = pennesTempRise P_abs G_perf C_th := by
  let Tinf := P_abs / G_perf
  let g := fun t => (Tinf - dT t) * Real.exp ((G_perf / C_th) * t)
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    convert ((hd x).const_sub Tinf).mul ((hasDerivAt_id' x).const_mul (G_perf / C_th)).exp using 1
    dsimp only [Tinf]
    field_simp [hG.ne', hC.ne']
    ring
  funext t
  have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv) t 0
  simp only [g, h0, sub_zero, mul_zero, Real.exp_zero, mul_one] at hconst
  have he := (eq_div_iff (Real.exp_pos ((G_perf / C_th) * t)).ne').mpr hconst
  rw [pennesTempRise, neg_mul, Real.exp_neg, mul_sub, mul_one, ← div_eq_mul_inv]
  dsimp only [Tinf] at he
  linarith

theorem pennesTempRise_bounded_mono (P_abs G_perf C_th : ℝ)
    (hP : 0 ≤ P_abs) (hG : 0 < G_perf) (hC : 0 < C_th) :
    (∀ t, 0 ≤ t → 0 ≤ pennesTempRise P_abs G_perf C_th t ∧
      pennesTempRise P_abs G_perf C_th t ≤ P_abs / G_perf) ∧
    Monotone (pennesTempRise P_abs G_perf C_th) := by
  have hTinf : 0 ≤ P_abs / G_perf := div_nonneg hP hG.le
  have hrate : 0 < G_perf / C_th := div_pos hG hC
  constructor
  · intro t ht
    have he : Real.exp (-(G_perf / C_th) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht)
    exact ⟨mul_nonneg hTinf (sub_nonneg.mpr he), by
      unfold pennesTempRise
      simpa using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (Real.exp_pos (-(G_perf / C_th) * t)).le) hTinf⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hrate.le))) 1) hTinf

end
end OptoFormalWave2
