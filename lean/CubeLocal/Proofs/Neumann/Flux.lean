-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Green

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

abbrev Fields (n : ℕ) := Lp (Vec n) 2 (U n)

variable {n : ℕ} {g f : Density n} {δ B : ℝ}

theorem grad_memLp (hf : ContDiff ℝ 1 f) : MemLp (grad f) 2 (U n) := by
  obtain ⟨C, hC⟩ := (cube_body n).compact.exists_bound_of_continuousOn
    (continuous_grad hf).continuousOn
  exact MemLp.of_bound (continuous_grad hf).aestronglyMeasurable C
    ((ae_cube n).mono fun x hx => hC x hx)

def gradL2 (f : Density n) (hf : ContDiff ℝ 1 f) : Fields n :=
  (grad_memLp hf).toLp (grad f)

theorem gradL2_ae (hf : ContDiff ℝ 1 f) : ⇑(gradL2 f hf) =ᵐ[U n] grad f :=
  (grad_memLp hf).coeFn_toLp

theorem inner_gradL2 (F : Fields n) (hf : ContDiff ℝ 1 f) :
    ⟪F, gradL2 f hf⟫_ℝ = ∫ x, ⟪F x, grad f x⟫_ℝ ∂U n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradL2_ae hf] with x hx
  rw [hx]

theorem grad_inner (k : Index n) (hf : ContDiff ℝ 1 f) :
    ⟪gradL2 (wave k) (smooth_wave k), gradL2 f hf⟫_ℝ = eigen k * coeff f k := by
  rw [inner_gradL2, ← green hf k]
  apply integral_congr_ae
  filter_upwards [gradL2_ae (smooth_wave k)] with x hx
  rw [hx]

/-- The k-th summand of the gradient of the Neumann inverse. -/
def term (g : Density n) (k : Index n) : Fields n :=
  (coeff g k / eigen k) • gradL2 (wave k) (smooth_wave k)

theorem term_inner (g : Density n) (k l : Index n) :
    ⟪term g k, term g l⟫_ℝ = if k = l then inverseTerm g k else 0 := by
  have hw : coeff (wave l) k = if l = k then 1 else 0 := orthonormal l k
  rw [term, term, real_inner_smul_left, real_inner_smul_right, grad_inner, hw]
  by_cases h : k = l
  · subst l
    simp only [ite_true, mul_one, inverseTerm]
    by_cases hk : eigen k = 0
    · simp [hk]
    field_simp
  · simp [h, Ne.symm h]

/-- Pythagoras for any finite truncation, including a possible zero mode. -/
theorem finite_energy (g : Density n) (s : Finset (Index n)) :
    ‖∑ k ∈ s, term g k‖ ^ 2 = ∑ k ∈ s, inverseTerm g k := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum]
  simp_rw [term_inner]
  simp [hk]

theorem term_summable (h : Data g δ B) : Summable (term g) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp h.inverse_hasSum.summable
    (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht => ?_⟩
  have hsq : ‖∑ k ∈ t, term g k‖ ^ 2 < ε ^ 2 := by
    rw [finite_energy]
    exact lt_of_le_of_lt (le_abs_self _) (hs t ht)
  exact (abs_lt_of_sq_lt_sq' hsq hε.le).2

/-- A genuine L² vector field. No pointwise convergence of derivatives is assumed. -/
def field (g : Density n) : Fields n := ∑' k, term g k

theorem field_norm_sq (h : Data g δ B) :
    ‖field g‖ ^ 2 = ∑' k, inverseTerm g k := by
  have ht : Tendsto (fun s : Finset (Index n) => ∑ k ∈ s, term g k) atTop (𝓝 (field g)) :=
    (term_summable h).hasSum
  have he := ht.norm.pow 2
  simp only [finite_energy] at he
  exact tendsto_nhds_unique he h.inverse_hasSum.summable.hasSum

theorem field_energy (h : Data g δ B) :
    (∫ x, ‖field g x‖ ^ 2 ∂U n) = ∫ t in Ioi 0, ∫ x, g x * P t g x ∂U n := by
  rw [← h.inverse_pairing, ← field_norm_sq h, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem term_test (h : Data g δ B) (hf : ContDiff ℝ 1 f) (k : Index n) :
    ⟪term g k, gradL2 f hf⟫_ℝ = coeff f k * coeff g k := by
  rw [term, real_inner_smul_left, grad_inner]
  by_cases hk : k = 0
  · simp [hk, h.coeff_zero]
  have he := (rate_pos.trans_le (eigen_ge hk)).ne'
  field_simp

theorem field_test_series (h : Data g δ B) (hf : ContDiff ℝ 1 f) :
    HasSum (fun k => coeff f k * coeff g k) ⟪field g, gradL2 f hf⟫_ℝ := by
  have ht : Tendsto (fun s : Finset (Index n) => ∑ k ∈ s, term g k) atTop (𝓝 (field g)) :=
    (term_summable h).hasSum
  have he := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := gradL2 f hf))
  simp only [sum_inner, term_test h hf] at he
  exact he

/-- The weak Neumann equation follows from the positive-time pairing and its
initial limit, without an assumption on completeness of a cosine basis. -/
theorem weak_neumann (h : Data g δ B) (hf : ContDiff ℝ 1 f) :
    (∫ x, ⟪field g x, grad f x⟫_ℝ ∂U n) = ∫ x, f x * g x ∂U n := by
  have hs := field_test_series h hf
  rw [← inner_gradL2 _ hf, ← hs.tsum_eq]
  let F (t : ℝ) (k : Index n) := coeff f k * coeff g k * damp t k
  have hl : Tendsto (fun t => ∑' k, F t k) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' k, coeff f k * coeff g k)) := by
    refine tendsto_tsum_of_dominated_convergence (f := F) hs.summable.norm (fun k => ?_) ?_
    · have hc : Continuous (fun t => F t k) := by unfold F damp; fun_prop
      have ht := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      simpa only [F, damp, mul_zero, exp_zero, mul_one] using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro k
      unfold F
      rw [norm_mul,
        Real.norm_of_nonneg (damp_nonneg _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (damp_le_one (le_of_lt ht) _)
  refine tendsto_nhds_unique (hl.congr' ?_) (weak_limit h.integrable hf.continuous)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp_rw [P_expansion h.integrable ht]
  rw [← (integrate_series (continuous_integrable_U hf.continuous) _
    (P_summable h.integrable ht)).2.tsum_eq]
  exact tsum_congr fun k => mul_assoc _ _ _

end Neumann
end CubeLocal
