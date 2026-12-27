-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Returned

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {x : Space n} {t : ℝ} {f g : Density n}

theorem P_mono (ht : 0 < t) (hf : Integrable f (U n)) (hg : Integrable g (U n))
    (h : ∀ y ∈ cube n, f y ≤ g y) (x : Space n) : P t f x ≤ P t g x := by
  refine integral_mono_ae (integrable_kernel hf ht x) (integrable_kernel hg ht x) ?_
  filter_upwards [ae_cube n] with y hy
  exact mul_le_mul_of_nonneg_right (h y hy) (kernel_nonneg ht _ _)

theorem P_const (ht : 0 < t) (a : ℝ) (x : Space n) : P t (fun _ => a) x = a := by
  rw [P, integral_const_mul, kernel_mass ht, mul_one]

theorem P_wave (ht : 0 < t) (k : Index n) (x : Space n) :
    P t (wave k) x = wave k x * damp t k := by
  rw [P_expansion (wave_integrable k) ht]
  have he (l : Index n) : coeff (wave k) l = if k = l then 1 else 0 := orthonormal k l
  simp_rw [he]
  simp

/-- Test functions for which the pointwise initial value is recovered. -/
private def Recovered (x : Space n) (f : Density n) : Prop :=
  Integrable f (U n) ∧ Tendsto (fun t => P t f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x))

private theorem rec_const (a : ℝ) : Recovered x (fun _ => a) := by
  refine ⟨integrable_const _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (P_const ht a x).symm

private theorem rec_add (hf : Recovered x f) (hg : Recovered x g) :
    Recovered x (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold P
  simp_rw [add_mul]
  rw [integral_add (integrable_kernel hf.1 ht x) (integrable_kernel hg.1 ht x)]

private theorem rec_mul (a : ℝ) (hf : Recovered x f) :
    Recovered x (fun y => a * f y) := by
  refine ⟨hf.1.const_mul a, (tendsto_const_nhds.mul hf.2).congr' ?_⟩
  filter_upwards with t
  unfold P
  simp_rw [mul_assoc, integral_const_mul]

private theorem rec_wave (k : Index n) : Recovered x (wave k) := by
  have hc : Continuous (fun t => wave k x * damp t k) := by unfold damp; fun_prop
  have ht : Tendsto (fun t => wave k x * damp t k) (𝓝[>] (0 : ℝ)) (𝓝 (wave k x)) := by
    simpa [damp] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  refine ⟨wave_integrable k, ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (P_wave ht' k x).symm

private def coordinate (i : Fin n) (y : Space n) := cos (π * (y i + 1) / 2)

private theorem rec_coordinate (i : Fin n) (j : ℕ) :
    Recovered x (fun y => cos (j * π * (y i + 1) / 2)) := by
  let k : Index n := fun l => if i = l then j else 0
  have he : (fun y : Space n => cos (j * π * (y i + 1) / 2)) =
      (fun y => (amp j)⁻¹ * wave k y) := by
    ext y
    have hw : wave k y = mode j (y i) := by
      unfold wave
      rw [Finset.prod_eq_single i]
      · simp [k]
      · intro l _ hl
        simp [k, Ne.symm hl]
      · simp
    have ha : amp j ≠ 0 := by unfold amp; split <;> positivity
    rw [hw, mode, inv_mul_cancel_left₀ ha]
  rw [he]
  exact rec_mul _ (rec_wave _)

/-- This squared distance in cosine coordinates is zero only on the diagonal in Q.
Its expectation is controlled by the first two harmonics in each coordinate. -/
private def separation (x y : Space n) := ∑ i, (coordinate i y - coordinate i x) ^ 2

private theorem rec_separation (x : Space n) : Recovered x (separation x) := by
  have h (i : Fin n) : Recovered x (fun y => (coordinate i y - coordinate i x) ^ 2) := by
    have h₁ : Recovered x (coordinate i) := by
      unfold coordinate; simpa using rec_coordinate (x := x) i 1
    have h₂ : Recovered x (fun y => cos (2 * (π * (y i + 1) / 2))) := by
      convert rec_coordinate (x := x) i 2 using 1
      ext y
      push_cast
      congr 1
      ring
    convert rec_add (rec_add (rec_mul (1/2) h₂) (rec_mul (-2 * coordinate i x) h₁))
      (rec_const (1/2 + coordinate i x ^ 2)) using 1
    ext y
    rw [cos_two_mul]
    unfold coordinate
    ring
  suffices ∀ s : Finset (Fin n), Recovered x
      (fun y => ∑ i ∈ s, (coordinate i y - coordinate i x) ^ 2) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using rec_const (x := x) 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using rec_add (h i) ih

private theorem separation_nonneg (x y : Space n) : 0 ≤ separation x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem separation_pos (hx : x ∈ cube n) {y : Space n} (hy : y ∈ cube n) (hne : x ≠ y) :
    0 < separation x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have ha {z : Space n} (hz : z ∈ cube n) : π * (z i + 1) / 2 ∈ Icc 0 π := by
    have h₁ : -1 ≤ z i := hz.1 i
    have h₂ : z i ≤ 1 := hz.2 i
    constructor <;> nlinarith [pi_pos]
  have hc : coordinate i y ≠ coordinate i x := by
    intro h
    have he := Real.injOn_cos (ha hy) (ha hx) h
    have hxy : π * (y i + 1) = π * (x i + 1) := by linarith
    exact hi (by linarith [mul_left_cancel₀ pi_ne_zero hxy])
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hc)).trans_le (Finset.single_le_sum
    (f := fun j => (coordinate j y - coordinate j x) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

theorem continuous_integrable_U (hf : Continuous f) : Integrable f (U n) := by
  rw [U_eq]
  exact (hf.continuousOn.integrableOn_compact (cube_body n).compact).smul_measure
    ENNReal.ofReal_ne_top

private theorem upper_barrier (hx : x ∈ cube n) (hf : Continuous f) {a : ℝ} (ha : f x < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P t f x < a := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  let S := cube n ∩ {y | b ≤ f y}
  have hc : IsCompact S := (cube_body n).compact.inter_right (isClosed_le continuous_const hf)
  have hmajor : ∃ c : ℝ, ∀ y ∈ cube n, f y ≤ b + c * separation x y := by
    rcases S.eq_empty_or_nonempty with he | he
    · refine ⟨0, fun y hy => ?_⟩
      have h : ¬ b ≤ f y := fun h => by
        have : y ∈ S := ⟨hy, h⟩
        simp [he] at this
      simpa using (lt_of_not_ge h).le
    have hsep : Continuous (separation x) := by unfold separation coordinate; fun_prop
    obtain ⟨z, hz, hzmin⟩ := hc.exists_isMinOn he hsep.continuousOn
    obtain ⟨w, hw, hwmax⟩ := hc.exists_isMaxOn he hf.continuousOn
    have hz' : 0 < separation x z := separation_pos hx hz.1 (fun h => by
      have h' : b ≤ f z := hz.2
      rw [← h] at h'
      exact (not_le.mpr hb) h')
    let c := (f w - b) / separation x z
    have hc' : 0 ≤ c := div_nonneg (sub_nonneg.mpr hw.2) hz'.le
    refine ⟨c, fun y hy => ?_⟩
    rcases le_total (f y) b with h | h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg hc' (separation_nonneg _ _)))
    have hy' : y ∈ S := ⟨hy, h⟩
    have hm : f y ≤ f w := hwmax hy'
    have heq : c * separation x z = f w - b := div_mul_cancel₀ _ hz'.ne'
    linarith [mul_le_mul_of_nonneg_left (show separation x z ≤ separation x y from hzmin hy') hc']
  obtain ⟨c, hle⟩ := hmajor
  have hh := rec_add (rec_const b) (rec_mul c (rec_separation x))
  have hlt : b + c * separation x x < a := by simpa [separation] using hba
  filter_upwards [self_mem_nhdsWithin, hh.2.eventually (gt_mem_nhds hlt)] with t ht ht'
  exact lt_of_le_of_lt (P_mono ht (continuous_integrable_U hf) hh.1 hle x) ht'

/-- Approximation of the identity at every point of the closed cube, including corners.
No completeness theorem for a Fourier basis is required. -/
theorem P_tendsto (hx : x ∈ cube n) (hf : Continuous f) :
    Tendsto (fun t => P t f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => upper_barrier hx hf ha⟩
  have h := upper_barrier hx hf.neg (show (-f) x < -a from neg_lt_neg ha)
  simpa only [P, Pi.neg_apply, neg_mul, integral_neg, neg_lt_neg_iff] using h

/-- Self-adjointness at positive time even for two L¹ inputs. -/
theorem duality (ht : 0 < t) (hf : Integrable f (U n)) (hg : Integrable g (U n)) :
    (∫ x, f x * P t g x ∂U n) = ∫ x, g x * P t f x ∂U n := by
  simp_rw [P_expansion hg ht, P_expansion hf ht]
  rw [← (integrate_series hf _ (P_summable hg ht)).2.tsum_eq,
      ← (integrate_series hg _ (P_summable hf ht)).2.tsum_eq]
  exact tsum_congr fun k => by ring

theorem P_bounded (ht : 0 < t) (hf : Integrable f (U n)) {C : ℝ}
    (hb : ∀ y ∈ cube n, ‖f y‖ ≤ C) (x : Space n) : ‖P t f x‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_le]
  have hh (y) (hy : y ∈ cube n) := abs_le.mp (show |f y| ≤ C by simpa using hb y hy)
  constructor
  · exact (P_const ht (-C) x).symm.le.trans
      (P_mono ht (integrable_const _) hf (fun y hy => (hh y hy).1) x)
  · exact (P_mono ht hf (integrable_const C) (fun y hy => (hh y hy).2) x).trans_eq
      (P_const ht C x)

/-- Weak recovery of any integrable density against continuous tests, by duality
and dominated convergence on the cube. -/
theorem weak_limit (hg : Integrable g (U n)) (hf : Continuous f) :
    Tendsto (fun t => ∫ x, f x * P t g x ∂U n) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, f x * g x ∂U n)) := by
  obtain ⟨C, hC⟩ := (cube_body n).compact.exists_bound_of_continuousOn hf.continuousOn
  have hi := continuous_integrable_U hf
  have h : Tendsto (fun t => ∫ x, g x * P t f x ∂U n) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, g x * f x ∂U n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * C)
      ?_ ?_ (hg.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hg.aestronglyMeasurable.mul (P_integrable hi ht).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (P_bounded ht hi hC x) (norm_nonneg _)
    · filter_upwards [ae_cube n] with x hx
      exact tendsto_const_nhds.mul (P_tendsto hx hf)
  simp_rw [mul_comm (f _) (g _)]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact duality ht hg hi

end Heat
end CubeLocal
