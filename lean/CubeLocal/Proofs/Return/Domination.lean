-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Map

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

theorem Data.measure_le (D : Data f δ) {S : Set (Space n)} (hS : MeasurableSet S) :
    law f S ≤ ENNReal.ofReal (Real.exp 1 * (2 ^ n : ℝ)⁻¹) * volume S := by
  rw [law_apply hS, ← setLIntegral_const]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (D.peak x)

theorem uniform_apply {S : Set (Space n)} (hS : MeasurableSet S) :
    Heat.U n S = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹) * volume (S ∩ cube n) := by
  rw [Heat.U_eq, smul_apply, Measure.restrict_apply hS, smul_eq_mul]

/-- All mass already in the cube is retained, including its boundary. -/
theorem target_lower (f : Density n) {S : Set (Space n)} (hS : MeasurableSet S) :
    law f (S ∩ cube n) ≤ target f S := by
  have hs : (S ∩ cube n) ×ˢ (univ : Set (Space n)) ⊆ send ⁻¹' S := by
    intro p hp
    have hc := hp.1.2
    simpa [send, hc] using (show p.1 ∈ S from hp.1.1)
  rw [target, Measure.map_apply (send_meas _) hS]
  exact le_trans (by rw [joint, Measure.prod_prod, measure_univ, mul_one])
    (measure_mono (μ := joint f) hs)

theorem target_parts (hf : EvenLaw f) {S : Set (Space n)} (hS : MeasurableSet S) :
    target f S ≤ law f (S ∩ cube n) + law f (invert ⁻¹' S ∩ shell n) + Heat.U n S := by
  let : IsProbabilityMeasure (law f) := law_prob hf
  let A := (S ∩ cube n) ×ˢ (univ : Set (Space n))
  let B := (invert ⁻¹' S ∩ shell n) ×ˢ (univ : Set (Space n))
  let C := (univ : Set (Space n)) ×ˢ S
  have hs : send ⁻¹' S ⊆ (A ∪ B) ∪ C := by
    intro p hp
    change send p ∈ S at hp
    unfold send at hp
    split_ifs at hp with hc hm
    · exact Or.inl (Or.inl ⟨⟨hp, hc⟩, mem_univ _⟩)
    · exact Or.inl (Or.inr ⟨⟨hp, hm⟩, mem_univ _⟩)
    · exact Or.inr ⟨mem_univ _, hp⟩
  rw [target, Measure.map_apply (send_meas _) hS]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  have h := add_le_add_left (measure_union_le (μ := joint f) A B) ((joint f) C)
  simpa only [A, B, C, joint, Measure.prod_prod, measure_univ, mul_one, one_mul] using h

theorem Data.target_upper (D : Data f δ) {S : Set (Space n)} (hS : MeasurableSet S) :
    target f S ≤ ENNReal.ofReal (Heat.returnedFactor n) * Heat.U n S := by
  have hJ := jac_pos n
  have h₁ : law f (S ∩ cube n) ≤ ENNReal.ofReal (Real.exp 1) * Heat.U n S := by
    rw [uniform_apply hS, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact D.measure_le (hS.inter (cube_measurable n))
  have h₂ : law f (invert ⁻¹' S ∩ shell n) ≤
      ENNReal.ofReal (Real.exp 1 * jac n) * Heat.U n S := by
    refine (D.measure_le (((invert_meas n) hS).inter (measurable_shell n))).trans ?_
    refine le_trans (mul_le_mul_right (shell_volume (show 0 < n by linarith [D.dim]) hS) _) ?_
    rw [uniform_apply hS, ENNReal.ofReal_mul (Real.exp_pos 1).le,
      ENNReal.ofReal_mul (Real.exp_pos 1).le]
    exact le_of_eq (by ring)
  refine (target_parts D.hf hS).trans ((add_le_add (add_le_add h₁ h₂) le_rfl).trans ?_)
  change _ ≤ ENNReal.ofReal (Real.exp 1 + Real.exp 1 * jac n + 1) * Heat.U n S
  rw [ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), ENNReal.ofReal_one,
    add_mul, add_mul, one_mul]

theorem returnedFactor_nonneg (n : ℕ) : 0 ≤ Heat.returnedFactor n := by
  unfold Heat.returnedFactor
  positivity

end Return
end CubeLocal
