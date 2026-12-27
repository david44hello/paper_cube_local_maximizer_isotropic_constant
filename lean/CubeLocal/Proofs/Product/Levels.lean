-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Law
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {t : ℝ}

/-- Sublevel sets of minus the logarithm of the section volume, indexed
instead by twice the section volume. -/
def H (f : Density n) (t : ℝ) := {y | t ≤ 2 * a f y ^ n}

theorem H_measurable (hn : 0 < n) (hf : EvenLaw f) (t : ℝ) : MeasurableSet (H f t) :=
  measurableSet_le measurable_const (measurable_const.mul ((a_measurable hn hf).pow_const _))

theorem H_anti (f : Density n) {s t : ℝ} (h : s ≤ t) : H f t ⊆ H f s :=
  fun _ hx => h.trans hx

theorem H_pos (hn : 0 < n) (hf : EvenLaw f) (ht : 0 < t) {y : Space n}
    (hy : y ∈ H f t) : 0 < a f y := by
  rcases (a_nonneg hn hf y).eq_or_lt with he|he
  · have : 0 < 2 * a f y ^ n := ht.trans_le hy
    simp [← he,zero_pow hn.ne'] at this
  exact he

theorem H_sub (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (ht : 0 < t) :
    H f t ⊆ dilate (hi n) (cube n) :=
  fun _ hy => a_support hn hf hs (H_pos (by omega) hf ht hy)

theorem H_finite (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (ht : 0 < t) :
    volume (H f t) ≠ ⊤ := ((measure_mono (H_sub hn hf hs ht)).trans_lt
      (scaled_compact _ _).measure_lt_top).ne

theorem H_sandwich (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (ht : 0 < t) :
    0 < vol (H f 1) ∧ vol (H f t) ≤ 2 * vol (H f 1) := by
  have hl : dilate (lo n) (cube n) ⊆ H f 1 := by
    intro y hy
    change 1 ≤ 2 * a f y ^ n
    linarith [(small_powers hn (by omega : n ≤ 2*n+2)).1,
      pow_le_pow_left₀ (lo_pos hn).le (a_lower hn hf hs hy) n]
  have hlo : vol (dilate (lo n) (cube n)) ≤ vol (H f 1) :=
    measureReal_mono hl (H_finite hn hf hs one_pos)
  have hhi : vol (H f t) ≤ vol (dilate (hi n) (cube n)) :=
    measureReal_mono (H_sub hn hf hs ht) (scaled_compact _ _).measure_lt_top.ne
  rw [vol_scaled (lo_pos hn).le] at hlo
  rw [vol_scaled (by unfold hi radius; positivity)] at hhi
  have hv := (cube_body n).vol_pos
  obtain ⟨hl',hu'⟩ := small_powers hn (by omega : n ≤ 2*n+2)
  exact ⟨(mul_pos (pow_pos (lo_pos hn) n) hv).trans_le hlo,
    by linarith [mul_le_mul_of_nonneg_right hl' hv.le, mul_le_mul_of_nonneg_right hu' hv.le]⟩

theorem midpoint_H (hn : 0 < n) (hf : EvenLaw f) (ht : 0 < t)
    {x y : Space n} (hx : x ∈ H f 1) (hy : y ∈ H f (t^2)) :
    (1/2:ℝ) • x + (1/2:ℝ) • y ∈ H f t := by
  have hp := H_pos hn hf one_pos hx
  have hq := H_pos hn hf (pow_pos ht 2) hy
  have ha := a_top hn hf hp
  have hb := a_top hn hf hq
  have hc := (BallMoment.convex (Y_law hf)) ha hb (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← pair_mix, smul_smul,smul_smul,← add_smul] at hc
  have he := (section_iff hn hf _ (by positivity : (0:ℝ) < 1/2*a f x + 1/2*a f y)).mp hc
  have hu := pow_le_pow_left₀ (mul_pos hp hq).le
    (show a f x * a f y ≤ (a f ( (1/2:ℝ) • x + (1/2:ℝ) • y))^2 by
      nlinarith [sq_nonneg (a f x - a f y)]) n
  rw [mul_pow,← pow_mul,mul_comm 2 n,pow_mul] at hu
  change 1 ≤ 2 * a f x ^ n at hx
  change t^2 ≤ 2 * a f y ^ n at hy
  change t ≤ 2 * a f _ ^ n
  have hz := pow_nonneg (a_nonneg hn hf ((1/2:ℝ) • x + (1/2:ℝ) • y)) n
  nlinarith [mul_le_mul hx hy (sq_nonneg _) (by positivity)]

private theorem midpoint_vol {X Y Z : Set (Space n)} (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hz : MeasurableSet Z) (hfin : volume Z ≠ ⊤)
    (h : ∀ x ∈ X, ∀ y ∈ Y, (1/2:ℝ) • x + (1/2:ℝ) • y ∈ Z) :
    vol X * vol Y ≤ vol Z ^ 2 := by
  have key := PDE.PrekopaLeindlerProof.ennreal_vec n (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (f := X.indicator 1) (g := Y.indicator 1) (k := Z.indicator 1)
    (measurable_one.indicator hx) (measurable_one.indicator hy) (measurable_one.indicator hz)
    (fun x y => by
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      by_cases h1 : x ∈ X
      · by_cases h2 : y ∈ Y
        · rw [indicator_of_mem (h x h1 y h2)]
          simp [h1,h2]
        · simp [h2]
      · simp [h1])
  rw [lintegral_indicator_one hx,lintegral_indicator_one hy,lintegral_indicator_one hz,
    show (1:ℝ)-1/2 = 1/2 by norm_num,← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at key
  have hh := ENNReal.rpow_le_rpow key (by norm_num : (0:ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul,show (1:ℝ)/2 * 2 = 1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_two] at hh
  simpa only [vol,Measure.real,ENNReal.toReal_mul, ENNReal.toReal_pow] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top hfin) hh

/-- One midpoint comparison suffices for the whole entropy tail. -/
theorem tail_level (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    vol (H f (t^2) \ H f 1) ≤ 3 * vol (H f t \ H f 1) := by
  have hn0 : 0 < n := by omega
  have ht2 := pow_pos ht.1 2
  have he := midpoint_vol (H_measurable hn0 hf 1) (H_measurable hn0 hf (t^2))
    (H_measurable hn0 hf t) (H_finite hn hf hs ht.1)
    (fun _ hx _ hy => midpoint_H hn0 hf ht.1 hx hy)
  obtain ⟨hp,hu⟩ := H_sandwich hn hf hs ht.1
  have hle : vol (H f 1) ≤ vol (H f t) :=
    measureReal_mono (H_anti f ht.2) (H_finite hn hf hs ht.1)
  have hsd {s : ℝ} (hl : 0 < s) (hs' : s ≤ 1) :
      vol (H f s \ H f 1) = vol (H f s) - vol (H f 1) :=
    measureReal_sdiff (H_anti f hs') (H_measurable hn0 hf _) (H_finite hn hf hs hl)
  rw [hsd ht.1 ht.2,hsd ht2 (pow_le_one₀ ht.1.le ht.2)]
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hle)]

end Product
end CubeLocal
