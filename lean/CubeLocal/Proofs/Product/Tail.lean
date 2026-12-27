-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Levels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {P : Set (Space n)} {b t : ℝ}

def tail (f : Density n) : Density n := (H f 1)ᶜ.indicator (fun y => 2 * a f y ^ n)
def rootTail (f : Density n) : Density n := fun y => Real.sqrt (tail f y)

theorem tail_bounds (hn : 0 < n) (hf : EvenLaw f) (y : Space n) :
    0 ≤ tail f y ∧ tail f y ≤ 1 := by
  by_cases hy : y ∈ H f 1
  · simp [tail,hy]
  · rw [tail,indicator_of_mem hy]
    exact ⟨mul_nonneg zero_le_two (pow_nonneg (a_nonneg hn hf y) n),
      le_of_not_ge (show ¬1 ≤ 2 * a f y ^ n from hy)⟩

theorem tail_measurable (hn : 0 < n) (hf : EvenLaw f) : Measurable (tail f) :=
  (measurable_const.mul ((a_measurable hn hf).pow_const _)).indicator (H_measurable hn hf _).compl

theorem root_bounds (hn : 0 < n) (hf : EvenLaw f) (y : Space n) :
    0 ≤ rootTail f y ∧ rootTail f y ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (tail_bounds hn hf y).2⟩

theorem tail_set (f : Density n) (ht : 0 < t) :
    {y | t ≤ tail f y} = H f t \ H f 1 := by
  ext y
  by_cases hy : y ∈ H f 1
  · simp [tail,hy,ht.not_ge]
  · simp [tail,hy]; rfl

theorem root_set (hn : 0 < n) (hf : EvenLaw f) (ht : 0 < t) :
    {y | t ≤ rootTail f y} = H f (t^2) \ H f 1 := by
  rw [← tail_set f (pow_pos ht 2)]
  exact Set.ext fun y => Real.le_sqrt ht.le (tail_bounds hn hf y).1

theorem root_integrable (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) : Integrable (rootTail f) := by
  have hn0 : 0 < n := by omega
  let S := dilate (hi n) (cube n)
  have hc := scaled_compact (hi n) n
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  refine hi.mono' (tail_measurable hn0 hf).sqrt.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (root_bounds hn0 hf y).1]
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy];exact (root_bounds hn0 hf y).2
  · have ha := le_antisymm (le_of_not_gt (mt (a_support hn hf hs) hy)) (a_nonneg hn0 hf y)
    by_cases he : y ∈ H f 1 <;> simp [rootTail,tail,ha,zero_pow hn0.ne',hy,he]

theorem layer_integrable {g : Density n}
    (hsub : ∀ t : ℝ, 0 < t → {x | t ≤ g x} ⊆ dilate (hi n) (cube n)) :
    IntegrableOn (fun t => vol {x | t ≤ g x}) (Ioc (0:ℝ) 1) := by
  have hm : Antitone (fun t : ℝ => volume {x | t ≤ g x}) :=
    fun s t h => measure_mono (fun _ hx => h.trans hx)
  have hi : IntegrableOn (fun _ : ℝ => vol (dilate (hi n) (cube n))) (Ioc 0 1) :=
    integrableOn_const
  apply hi.mono' hm.measurable.ennreal_toReal.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact measureReal_mono (hsub t ht.1) (scaled_compact _ _).measure_lt_top.ne

/-- Layer cake with squared thresholds replaces a tail summation. -/
theorem root_integral (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    (∫ y, rootTail f y) ≤ 3 * ∫ y, tail f y := by
  have hn0 : 0 < n := by omega
  have ht : Integrable (tail f) :=
    ((a_mass hn0 hf).1.const_mul 2).indicator (H_measurable hn0 hf _).compl
  have hu := root_integrable hn hf hs
  have htl := layer_integrable (g := tail f) (fun t hp => by
    rw [tail_set f hp];exact sdiff_subset.trans (H_sub hn hf hs hp))
  have hul := layer_integrable (g := rootTail f) (fun t hp => by
    rw [root_set hn0 hf hp];exact sdiff_subset.trans (H_sub hn hf hs (pow_pos hp 2)))
  rw [ht.integral_eq_integral_Ioc_meas_le (M := 1)
      (Eventually.of_forall fun y => (tail_bounds hn0 hf y).1)
      (Eventually.of_forall fun y => (tail_bounds hn0 hf y).2),
    hu.integral_eq_integral_Ioc_meas_le (M := 1)
      (Eventually.of_forall fun y => (root_bounds hn0 hf y).1)
      (Eventually.of_forall fun y => (root_bounds hn0 hf y).2), ← integral_const_mul]
  apply setIntegral_mono_on hul (htl.const_mul 3) measurableSet_Ioc
  intro t ht'
  rw [root_set hn0 hf ht'.1,tail_set f ht'.1]
  exact tail_level hn hf hs ht'

theorem b_pow (hn : 2 ≤ n) (hl : lo n ≤ b) (hu : b ≤ hi n) {k : ℕ} (hk : k ≤ 2*n+2) :
    99/100 ≤ b^k ∧ b^k ≤ 101/100 :=
  ⟨(small_powers hn hk).1.trans (pow_le_pow_left₀ (lo_pos hn).le hl _),
    (pow_le_pow_left₀ ((lo_pos hn).le.trans hl) hu _).trans (small_powers hn hk).2⟩

theorem root_le_err (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f)
    (hP : Body P) (hl : lo n ≤ b) (hu : b ≤ hi n) :
    (∫ y, rootTail f y) ≤ 9 * E₀ f P b := by
  have hn0 : 0 < n := by omega
  have hb := (lo_pos hn).trans_le hl
  have he := (section_variation hn0 hf hP hb).1
  have ht : Integrable (tail f) :=
    ((a_mass hn0 hf).1.const_mul 2).indicator (H_measurable hn0 hf _).compl
  have hle (y : Space n) : tail f y ≤ 3 * err f P b y := by
    by_cases hy : y ∈ H f 1
    · rw [tail,indicator_of_notMem (notMem_compl_iff.mpr hy)]
      unfold err
      positivity
    rw [tail,indicator_of_mem hy,err,target]
    have hy' : 2 * a f y ^ n < 1 := lt_of_not_ge hy
    by_cases hx : y ∈ P
    · rw [indicator_of_mem hx]
      linarith [(b_pow hn hl hu (by omega : n ≤ 2*n+2)).1,neg_le_abs (a f y ^ n - b ^ n)]
    · rw [indicator_of_notMem hx, sub_zero, abs_of_nonneg (pow_nonneg (a_nonneg hn0 hf y) n)]
      linarith [pow_nonneg (a_nonneg hn0 hf y) n]
  have h1 := integral_mono ht (he.const_mul 3) hle
  rw [integral_const_mul] at h1
  unfold E₀
  linarith [root_integral hn hf hs]

end Product
end CubeLocal
