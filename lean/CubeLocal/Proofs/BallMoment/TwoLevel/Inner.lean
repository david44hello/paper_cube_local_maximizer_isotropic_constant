-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CubeLocal.Proofs.BallMoment.TwoLevel.Decay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

/-- The mean value of p(1-r²) with respect to the weight r^n dr on (0,1). -/
def meanLoss (p : ℝ) := 2 * p / (p + 1)

/-- A coefficient strictly below two, retaining some slack on both sides of the unit level. -/
def coeff (p : ℝ) := 2 - 1 / (2 * p)

theorem coeff_ge {p : ℝ} (hp : 4 ≤ p) : 1 ≤ coeff p := by
  unfold coeff
  have : 1 / (2 * p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

theorem coeff_lt {p : ℝ} (hp : 0 < p) : coeff p < 2 := sub_lt_self _ (by positivity)

theorem meanLoss_ge {p : ℝ} (hp : 4 ≤ p) : 1 ≤ meanLoss p :=
  (one_le_div (by linarith : 0 < p + 1)).mpr (by linarith)

private theorem small_value {p v : ℝ} (hp : 4 ≤ p) (hs : 0 < s) (hsp : s * p ≤ 1 / 16)
    (hv : 0 ≤ v) (hu : v ≤ 2 * s) :
    meanLoss p * v ≤ coeff p * (v * Real.exp (-v)) := by
  have hp0 : 0 < p := by linarith
  have h₁ : meanLoss p ≤ 2 - 1 / p := by
    unfold meanLoss
    field_simp
    nlinarith
  have h₂ : 2 - 1 / p ≤ coeff p * (1 - 2 * s) := by
    unfold coeff
    field_simp
    nlinarith
  have h₃ : 1 - 2 * s ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  rw [mul_comm v (Real.exp (-v)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans (coeff_ge hp))))) hv

private theorem exp_diff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-u) - Real.exp (-v) ≤ v - u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - v)) (Real.exp_pos (-u)).le
  rw [← Real.exp_add, show u - v + -u = -v by ring] at h
  have h' := mul_le_of_le_one_right (sub_nonneg.mpr huv) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  linarith

/-- In the last thin layer the gain in V exp(-V) pays for the remaining
deficit in exp(-V). -/
private theorem layer_value {p a u v : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1 / 16)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 8) (huv : u ≤ v) (hv : v ≤ 1) :
    a * (1 - Real.exp (-v)) - coeff p * (v * Real.exp (-v)) ≤
    a * (1 - Real.exp (-u)) - coeff p * (u * Real.exp (-u)) := by
  have hd := exp_diff hu huv
  have he : 1 / 3 ≤ Real.exp (-v) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos v)
      ((Real.exp_le_exp.mpr hv).trans Real.exp_one_lt_three.le)
  have hgain : (v - u) / 8 ≤ v * Real.exp (-v) - u * Real.exp (-u) := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hu,
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr huv),
      mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr huv), huv]
  have hgain' := le_mul_of_one_le_left
    ((by linarith : 0 ≤ (v - u) / 8).trans hgain) (coeff_ge hp)
  linarith only [hgain', hgain, mul_le_mul_of_nonneg_left hd ha,
    mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr huv), huv]

/-- Pointwise comparison with a signed linear function which has zero
weighted integral. The slope is taken at the sign change of the kernel. -/
theorem TwoLevelData.inner_comparison (D : TwoLevelData f s h) (hx : UnitRay f x) :
    let p := (n : ℝ) + 2
    ∃ A : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      p * (1 - r ^ 2) * (1 - w f (r • x)) - coeff p * (V f (r • x) * w f (r • x)) ≤
      (p * (1 - r ^ 2) - meanLoss p) * (A * r) := by
  intro p
  have hp : 4 ≤ p := D.p_ge
  have hp0 : 0 < p := by linarith
  let z := Real.sqrt ((p - 1) / (p + 1))
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have he : p * (1 - z ^ 2) = meanLoss p := by
    unfold z meanLoss
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    field_simp
    ring
  have hzb : z ≤ b h := by
    by_contra! hlt
    have h : p * (1 - z ^ 2) ≤ p * (1 - b h ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ D.b_pos.le hlt.le _) _) hp0.le
    rw [he] at h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 1 / 16) ((meanLoss_ge hp).trans (h.trans D.band))
  let A := V f (z • x) / z
  have hA : 0 ≤ A := div_nonneg (V_nonneg D.law _) hz.le
  have hAs : A ≤ 2 * s := by
    refine (D.V_ratio hx hz hzb D.b_lt.le).trans ((div_le_iff₀ D.b_pos).mpr ?_)
    nlinarith [D.b_half, D.s_pos, D.V_b hx]
  refine ⟨A, fun r hr => ?_⟩
  have hr0 := hr.1
  have hr1 := hr.2
  let a := p * (1 - r ^ 2)
  let v := V f (r • x)
  have ha : 0 ≤ a := mul_nonneg hp0.le (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1))
  have hpos := (level_iff_V D.law).mp ((hx.level_iff D.law hr0.le).mpr hr1)
  have hv : 0 ≤ v := V_nonneg D.law _
  have hs : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * s →
      a * (1 - Real.exp (-u)) - coeff p * (u * Real.exp (-u)) ≤ (a - meanLoss p) * u := by
    intro u hu hu'
    have he' : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    linarith only [mul_le_mul_of_nonneg_left he' ha, small_value hp D.s_pos D.sp_small hu hu']
  rw [← exp_neg_V D.law hpos.1]
  change a * (1 - Real.exp (-v)) - coeff p * (v * Real.exp (-v)) ≤ (a - meanLoss p) * (A * r)
  by_cases hrb : r ≤ b h
  · have hvs : v ≤ 2 * s := (D.V_small hx hr0.le hrb).trans (by linarith [D.s_pos])
    refine (hs v hv hvs).trans ?_
    rcases le_total r z with hrz | hzr
    · have hma : meanLoss p ≤ a := by
        rw [← he]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hr0.le hrz _) _) hp0.le
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr0).mp
        (D.V_ratio hx hr0 hrz (hzb.trans D.b_lt.le))) (sub_nonneg.mpr hma)
    · have ham : a ≤ meanLoss p := by
        rw [← he]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hz.le hzr _) _) hp0.le
      exact mul_le_mul_of_nonpos_left ((le_div_iff₀ hr0).mp (D.V_ratio hx hz hzr hr1))
        (sub_nonpos.mpr ham)
  · have hbr := le_of_not_ge hrb
    have ha' : a ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ D.b_pos.le hbr _) 1)
        hp0.le).trans D.band
    have hu := mul_nonneg hA hr0.le
    have hu' := (mul_le_of_le_one_right hA hr1).trans hAs
    have huv : A * r ≤ v := (le_div_iff₀ hr0).mp (D.V_ratio hx hz (hzb.trans hbr) hr1)
    exact (layer_value hp ha ha' hu (hu'.trans (by linarith [D.s_small])) huv hpos.2).trans
      (hs _ hu hu')

end BallMoment
end CubeLocal
