import Mathlib
import Static
noncomputable section
namespace LeanStaticComposition
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
@[ext] structure O0 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
@[ext] structure O1 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
@[ext] structure O2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
@[ext] structure O3 where
  c0 : ℝ
  c1 : ℝ
def ValidParameters (p : O0) : Prop := (p.c0 ≥ (0.001 : ℝ)) ∧ (p.c0 ≤ (1000.0 : ℝ)) ∧ (p.c1 ≥ (1.0 : ℝ)) ∧ (p.c1 ≤ (1000000000.0 : ℝ)) ∧ (p.c2 ≥ (3.14159 : ℝ)) ∧ (p.c2 ≤ (3.1416 : ℝ)) ∧ (p.c3 ≥ (0.5 : ℝ)) ∧ (p.c3 ≤ (1.0 : ℝ)) ∧ (p.c0 > (0 : ℝ)) ∧ (p.c1 > (0 : ℝ)) ∧ (p.c2 > (0 : ℝ)) ∧ (p.c3 > (0 : ℝ))
def ValidO1 (p : O0) (x : O1) : Prop := (x.c0 ≥ (1e-07 : ℝ)) ∧ (x.c0 ≤ (0.1 : ℝ)) ∧ (x.c1 ≥ (0.0015 : ℝ)) ∧ (x.c1 ≤ (0.1 : ℝ)) ∧ (x.c2 ≥ (0.012 : ℝ)) ∧ (x.c2 ≤ (0.024 : ℝ)) ∧ (x.c3 ≥ (0.01 : ℝ)) ∧ (x.c3 ≤ (3600.0 : ℝ)) ∧ (x.c4 ≥ (0.1 : ℝ)) ∧ (x.c4 ≤ (100.0 : ℝ)) ∧ (x.c0 > (0 : ℝ)) ∧ (x.c2 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 > (0 : ℝ))
def ValidO2 (p : O0) (x : O2) : Prop := (x.c0 ≥ (0.0 : ℝ)) ∧ (x.c1 ≥ (0.0 : ℝ)) ∧ (x.c2 ≥ (0.0 : ℝ)) ∧ (x.c3 ≥ (0.01 : ℝ)) ∧ (x.c3 ≤ (3600.0 : ℝ)) ∧ (x.c4 ≥ (0.1 : ℝ)) ∧ (x.c4 ≤ (100.0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c0 > (0 : ℝ)) ∧ (x.c2 > (0 : ℝ)) ∧ (x.c3 > (0 : ℝ)) ∧ (x.c4 > (0 : ℝ))
def ValidO3 (p : O0) (x : O3) : Prop := (x.c0 ≥ (0.0 : ℝ)) ∧ (x.c1 ≥ (0.0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c0 > (0 : ℝ))
def map_0 (p : O0) (x : O1) : O2 := ⟨(((4 : ℝ) * (p.c3 * x.c0)) / (p.c2 * ((x.c2 * x.c1) ^ (2 : ℕ)))), (p.c3 * x.c0), (x.c2 * x.c1), x.c3, x.c4⟩
def map_1 (p : O0) (x : O2) : O3 := ⟨((x.c0 * x.c3) / p.c1), ((x.c1 * x.c4) / (p.c0 * x.c2))⟩
def Candidate (p : O0) (x : O1) : O3 := (map_1 p (map_0 p x))
def FrozenReference (p : O0) (x : O1) : O3 := ⟨(((((4 : ℝ) * (p.c3 * x.c0)) / (p.c2 * ((x.c2 * x.c1) ^ (2 : ℕ)))) * x.c3) / p.c1), (((p.c3 * x.c0) * x.c4) / (p.c0 * (x.c2 * x.c1)))⟩
theorem defined_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ((p.c2 * ((x.c2 * x.c1) ^ (2 : ℕ))) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem preserves_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ValidO2 p (map_0 p x) := by
  simp only [ValidParameters, ValidO1, ValidO2, map_0] at hp hx ⊢
  norm_num at hp hx
  rcases hp with ⟨_, _, _, _, _, _, _, _, hp0, hp1, hp2, hp3⟩
  rcases hx with ⟨_, _, _, _, _, _, h3lo, h3hi, h4lo, h4hi, hx0, hx2, hx1, hx3, hx4⟩
  have hPhi : (0 : ℝ) < p.c3 * x.c0 := by positivity
  have hd : (0 : ℝ) < x.c2 * x.c1 := by positivity
  have hE : (0 : ℝ) < 4 * (p.c3 * x.c0) / (p.c2 * (x.c2 * x.c1) ^ (2 : ℕ)) := by positivity
  exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, hPhi, hE, hd, hx3, hx4⟩
theorem defined_map_1 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : (p.c1 ≠ (0 : ℝ)) ∧ ((p.c0 * x.c2) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem preserves_map_1 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : ValidO3 p (map_1 p x) := by
  simp only [ValidParameters, ValidO2, ValidO3, map_1] at hp hx ⊢
  norm_num at hp hx
  rcases hp with ⟨_, _, _, _, _, _, _, _, hp0, hp1, hp2, hp3⟩
  rcases hx with ⟨_, _, _, _, _, _, _, hx1, hx0, hx2, hx3, hx4⟩
  have hph : (0 : ℝ) < x.c0 * x.c3 / p.c1 := by positivity
  have hth : (0 : ℝ) < x.c1 * x.c4 / (p.c0 * x.c2) := by positivity
  exact ⟨by norm_num; linarith, by norm_num; linarith, hth, hph⟩
theorem defined_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : (p.c1 ≠ (0 : ℝ)) ∧ ((p.c2 * ((x.c2 * x.c1) ^ (2 : ℕ))) ≠ (0 : ℝ)) ∧ ((p.c0 * (x.c2 * x.c1)) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
theorem nonempty_O1 : ∃ p : O0, ∃ x : O1, ValidParameters p ∧ ValidO1 p x := by
  refine ⟨⟨1, 100000, 3141595 / 1000000, 9 / 10⟩, ⟨1 / 1000, 1 / 100, 17 / 1000, 180, 1⟩, ?_⟩
  norm_num [ValidParameters, ValidO1]
theorem nonempty_O2 : ∃ p : O0, ∃ x : O2, ValidParameters p ∧ ValidO2 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O1
    exact ⟨p, map_0 p x, hp, preserves_map_0 p x hp hx⟩
theorem nonempty_O3 : ∃ p : O0, ∃ x : O3, ValidParameters p ∧ ValidO3 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O2
    exact ⟨p, map_1 p x, hp, preserves_map_1 p x hp hx⟩
theorem units_0 : ((((0 : Fin 6 → ℚ) + ((0 : Fin 6 → ℚ) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) - ((0 : Fin 6 → ℚ) + ((2 : ℚ) • ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (0 : Fin 6 → ℚ)))))) = (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_1 : (((0 : Fin 6 → ℚ) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) = ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_2 : (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (0 : Fin 6 → ℚ))) = ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_3 : ((![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) = ((![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_4 : ((0 : Fin 6 → ℚ)) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_5 : (((((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) + (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) - ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_6 : ((((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) + (0 : Fin 6 → ℚ)) - (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_7 : ((((((0 : Fin 6 → ℚ) + ((0 : Fin 6 → ℚ) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))))) - ((0 : Fin 6 → ℚ) + ((2 : ℚ) • ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (0 : Fin 6 → ℚ))))) + (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) - ((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((2 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_8 : (((((0 : Fin 6 → ℚ) + (((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) + (0 : Fin 6 → ℚ)) - (((((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) + ((2 : ℚ) • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) - ((3 : ℚ) • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) - (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) + ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) + (0 : Fin 6 → ℚ))))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem candidate_equals_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : Candidate p x = FrozenReference p x := by
  ext <;> rfl
end LeanStaticComposition

namespace LeanStaticComposition
open CategoryTheory
set_option maxHeartbeats 4000000
abbrev Parameters := {p : O0 // ValidParameters p}
theorem identity_O1 (p : O0) (x : O1) (hx : ValidO1 p x) : ValidO1 p (id x) := hx
def family_O1 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O1 // ValidO1 p.val x})
theorem identity_O2 (p : O0) (x : O2) (hx : ValidO2 p x) : ValidO2 p (id x) := hx
def family_O2 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O2 // ValidO2 p.val x})
theorem identity_O3 (p : O0) (x : O3) (hx : ValidO3 p x) : ValidO3 p (id x) := hx
def family_O3 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O3 // ValidO3 p.val x})
def admissible_map_0 (p : O0) (hp : ValidParameters p) : {x : O1 // ValidO1 p x} → {y : O2 // ValidO2 p y} := fun x => ⟨map_0 p x.val, preserves_map_0 p x.val hp x.property⟩
theorem left_identity_map_0 (p : O0) (hp : ValidParameters p) : (admissible_map_0 p hp) ∘ id = admissible_map_0 p hp := rfl
theorem right_identity_map_0 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_0 p hp) = admissible_map_0 p hp := rfl
def family_map_0 : family_O1 ⟶ family_O2 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_0 p.val p.property)
theorem family_map_0_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (family_map_0.app ⟨p⟩ x).val = map_0 p.val x.val := rfl
def admissible_map_1 (p : O0) (hp : ValidParameters p) : {x : O2 // ValidO2 p x} → {y : O3 // ValidO3 p y} := fun x => ⟨map_1 p x.val, preserves_map_1 p x.val hp x.property⟩
theorem left_identity_map_1 (p : O0) (hp : ValidParameters p) : (admissible_map_1 p hp) ∘ id = admissible_map_1 p hp := rfl
theorem right_identity_map_1 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_1 p hp) = admissible_map_1 p hp := rfl
def family_map_1 : family_O2 ⟶ family_O3 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_1 p.val p.property)
theorem family_map_1_value (p : Parameters) (x : {x : O2 // ValidO2 p.val x}) : (family_map_1.app ⟨p⟩ x).val = map_1 p.val x.val := rfl
def candidate_family : family_O1 ⟶ family_O3 := family_map_0 ≫ family_map_1
theorem candidate_family_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (candidate_family.app ⟨p⟩ x).val = Candidate p.val x.val := by
  simp only [candidate_family, NatTrans.comp_app, types_comp_apply, family_map_0_value, family_map_1_value, Candidate]
def reference_family : family_O1 ⟶ family_O3 := FormalGen.StaticFamily.ofMap (fun p x => ⟨FrozenReference p.val x.val, by
  rw [← candidate_equals_reference p.val x.val p.property x.property]
  rw [← candidate_family_value p x]
  exact (candidate_family.app ⟨p⟩ x).property⟩)
theorem family_commutes : candidate_family = reference_family := by
  apply NatTrans.ext
  funext p x
  apply Subtype.ext
  change (candidate_family.app ⟨p.as⟩ x).val = FrozenReference p.as.val x.val
  rw [candidate_family_value]
  exact candidate_equals_reference p.as.val x.val p.as.property x.property
theorem composition_associative {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) : (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
end LeanStaticComposition

#print axioms LeanStaticComposition.ValidParameters
#print axioms LeanStaticComposition.ValidO1
#print axioms LeanStaticComposition.ValidO2
#print axioms LeanStaticComposition.ValidO3
#print axioms LeanStaticComposition.map_0
#print axioms LeanStaticComposition.map_1
#print axioms LeanStaticComposition.Candidate
#print axioms LeanStaticComposition.FrozenReference
#print axioms LeanStaticComposition.defined_map_0
#print axioms LeanStaticComposition.preserves_map_0
#print axioms LeanStaticComposition.defined_map_1
#print axioms LeanStaticComposition.preserves_map_1
#print axioms LeanStaticComposition.defined_reference
#print axioms LeanStaticComposition.nonempty_O1
#print axioms LeanStaticComposition.nonempty_O2
#print axioms LeanStaticComposition.nonempty_O3
#print axioms LeanStaticComposition.units_0
#print axioms LeanStaticComposition.units_1
#print axioms LeanStaticComposition.units_2
#print axioms LeanStaticComposition.units_3
#print axioms LeanStaticComposition.units_4
#print axioms LeanStaticComposition.units_5
#print axioms LeanStaticComposition.units_6
#print axioms LeanStaticComposition.units_7
#print axioms LeanStaticComposition.units_8
#print axioms LeanStaticComposition.candidate_equals_reference
#print axioms LeanStaticComposition.Parameters
#print axioms LeanStaticComposition.identity_O1
#print axioms LeanStaticComposition.family_O1
#print axioms LeanStaticComposition.identity_O2
#print axioms LeanStaticComposition.family_O2
#print axioms LeanStaticComposition.identity_O3
#print axioms LeanStaticComposition.family_O3
#print axioms LeanStaticComposition.admissible_map_0
#print axioms LeanStaticComposition.left_identity_map_0
#print axioms LeanStaticComposition.right_identity_map_0
#print axioms LeanStaticComposition.family_map_0
#print axioms LeanStaticComposition.family_map_0_value
#print axioms LeanStaticComposition.admissible_map_1
#print axioms LeanStaticComposition.left_identity_map_1
#print axioms LeanStaticComposition.right_identity_map_1
#print axioms LeanStaticComposition.family_map_1
#print axioms LeanStaticComposition.family_map_1_value
#print axioms LeanStaticComposition.candidate_family
#print axioms LeanStaticComposition.candidate_family_value
#print axioms LeanStaticComposition.reference_family
#print axioms LeanStaticComposition.family_commutes
#print axioms LeanStaticComposition.composition_associative
#print axioms FormalGen.StaticFamily.ofMap_id
#print axioms FormalGen.StaticFamily.ofMap_comp
#print axioms FormalGen.StaticFamily.ofMap_eq
#print axioms FormalGen.StaticFamily.product_fiber
#print axioms FormalGen.StaticFamily.copy
#print axioms FormalGen.StaticFamily.discard
#print axioms FormalGen.StaticFamily.monoidal
#print axioms FormalGen.StaticFamily.symmetric
