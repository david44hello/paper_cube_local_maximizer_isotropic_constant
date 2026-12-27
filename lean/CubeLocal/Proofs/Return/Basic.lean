-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Returned
public import CubeLocal.Proofs.TvSplit
public import CubeLocal.Proofs.Entropy
public import CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

theorem cube_iff_norm (x : Space n) : x ∈ cube n ↔ ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · intro hx i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1 i, hx.2 i⟩
  · intro h
    simp only [Real.norm_eq_abs, abs_le] at h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem cube_measurable (n : ℕ) : MeasurableSet (cube n) := measurableSet_Icc

theorem unif_nonneg (n : ℕ) : ∀ x, 0 ≤ unif (cube n) x := (cube_body _).evenLaw.nonneg
theorem unif_mass (n : ℕ) : (∫ x, unif (cube n) x) = 1 := (cube_body _).evenLaw.mass

theorem law_prob (hf : EvenLaw f) : IsProbabilityMeasure (law f) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg),
    hf.mass, ENNReal.ofReal_one]

theorem law_apply {S : Set (Space n)} (hS : MeasurableSet S) :
    law f S = ∫⁻ x in S, ENNReal.ofReal (f x) := withDensity_apply _ hS

theorem real_law (hf : EvenLaw f) {S : Set (Space n)} (hS : MeasurableSet S) :
    (law f).real S = ∫ x in S, f x := by
  rw [Measure.real, law_apply hS, ← ofReal_integral_eq_lintegral_ofReal
    hf.integrable.integrableOn (Eventually.of_forall hf.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)]

theorem tv_symm (f g : Density n) : tv f g = tv g f := by
  simp only [tv, abs_sub_comm (f _) (g _)]

theorem positive_integrable {g : Density n} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => max (f x - g x) 0) := (hf.sub hg).pos_part

theorem law_le_tv {g : Density n} (hf : EvenLaw f) (hg : EvenLaw g)
    {S : Set (Space n)} (hS : MeasurableSet S) :
    (law f).real S ≤ (law g).real S + tv f g := by
  have h := positive_integrable hf.integrable hg.integrable
  have h₁ := setIntegral_mono_set h.integrableOn
    (Eventually.of_forall (fun x => le_max_right (f x - g x) 0))
    (subset_univ S).eventuallySubset
  rw [setIntegral_univ, tv_pos_part hg.mass hf.mass, tv_symm g f] at h₁
  rw [real_law hf hS, real_law hg hS, add_comm, ← sub_le_iff_le_add, ← integral_sub
    hf.integrable.integrableOn hg.integrable.integrableOn]
  exact (integral_mono (hf.integrable.integrableOn.sub hg.integrable.integrableOn)
    h.integrableOn (fun x => le_max_left _ _)).trans h₁

/-- Positive TV case. The zero case uses the diagonal coupling. -/
structure Data (f : Density n) (δ : ℝ) : Prop where
  dim : 2 ≤ n
  hf : EvenLaw f
  pos : 0 < δ
  eq : tv f (unif (cube n)) = δ
  small : δ < 1 / (64 * (n : ℝ)^2)

namespace Data
variable (D : Data f δ)
include D

theorem n_ge : 2 ≤ (n : ℝ) := by exact_mod_cast D.dim
theorem n_pos : 0 < (n : ℝ) := by linarith [D.n_ge]
theorem n_sq : (n : ℝ)^2 * δ < 1 / 64 := by
  have hn := D.n_pos
  linarith [(lt_div_iff₀ (by positivity : 0 < 64 * (n : ℝ)^2)).mp D.small]
theorem n_mul : (n : ℝ) * δ < 1 / 64 := by
  have hn : (n : ℝ) ≤ n ^ 2 := by nlinarith [D.n_ge]
  exact (mul_le_mul_of_nonneg_right hn D.pos.le).trans_lt D.n_sq
theorem tiny : δ < 1 / 64 := by
  nlinarith [D.n_mul, D.n_ge, D.pos]

end Data
end Return
end CubeLocal
