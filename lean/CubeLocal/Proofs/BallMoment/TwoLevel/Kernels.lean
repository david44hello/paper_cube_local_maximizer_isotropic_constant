-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.TwoLevel.Inner
public import CubeLocal.Proofs.BallMoment.TwoLevel.Inclusions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

def innerKernel (n : ℕ) (r : ℝ) : ℝ :=
  ((n + 2 : ℝ) - meanLoss (n + 2)) * r ^ n - (n + 2 : ℝ) * r ^ (n + 2)

def outerKernel (p r : ℝ) : ℝ :=
  p * r ^ (-2 * p - 1) - (p + 1) * r ^ (-2 * p - 3)


theorem integral_innerKernel (n : ℕ) :
    IntegrableOn (innerKernel n) (Ioc 0 1) ∧ (∫ r in Ioc 0 1, innerKernel n r) = 0 := by
  have hi (k : ℕ) : IntegrableOn (fun r : ℝ => r ^ k) (Ioc 0 1) :=
    (continuous_id.pow k).integrableOn_Ioc
  refine ⟨((hi n).const_mul _).sub ((hi (n + 2)).const_mul _), ?_⟩
  unfold innerKernel
  rw [integral_sub ((hi n).const_mul _) ((hi (n + 2)).const_mul _),
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, meanLoss, Nat.cast_add,
    Nat.cast_ofNat]
  field_simp
  ring

theorem integral_outerKernel {p : ℝ} (hp : 0 < p) :
    IntegrableOn (outerKernel p) (Ioi 1) ∧ (∫ r in Ioi 1, outerKernel p r) = 0 := by
  have h₁ : -2 * p - 1 < -1 := by linarith
  have h₂ : -2 * p - 3 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt h₁ zero_lt_one).const_mul p
  have hj := (integrableOn_Ioi_rpow_of_lt h₂ zero_lt_one).const_mul (p + 1)
  refine ⟨hi.sub hj, ?_⟩
  unfold outerKernel
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt h₁ zero_lt_one, integral_Ioi_rpow_of_lt h₂ zero_lt_one,
    Real.one_rpow, Real.one_rpow, show -2 * p - 3 + 1 = -2 * (p + 1) by ring, sub_add_cancel]
  field_simp
  ring

theorem innerKernel_eq (hn : 0 < n) (r A : ℝ) :
    let p := (n : ℝ) + 2
    r ^ (n - 1) * ((p * (1 - r ^ 2) - meanLoss p) * (A * r)) = A * innerKernel n r := by
  intro p
  have h : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  calc
    _ = r ^ (n - 1) * r * ((p * (1 - r ^ 2) - meanLoss p) * A) := by ring
    _ = _ := by rw [h, innerKernel]; unfold p; ring

theorem outerKernel_eq {p r : ℝ} (hr : 0 < r) :
    outerKernel p r = (p * (r ^ 2 - 1) - 1) * r ^ (-2 * p - 3) := by
  rw [outerKernel, show -2 * p - 1 = 2 + (-2 * p - 3) by ring,
    Real.rpow_add hr, Real.rpow_two]
  ring

theorem outerKernel_mul {r : ℝ} (hn : 0 < n) (hr : 0 < r) (u : ℝ) :
    let p := (n : ℝ) + 2
    r ^ (n - 1) * ((p * (r ^ 2 - 1) - 1) * u) =
      (r ^ (3 * p) * u) * outerKernel p r := by
  intro p
  rw [outerKernel_eq hr]
  have he : r ^ (n - 1) = r ^ (3 * p) * r ^ (-2 * p - 3) := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    congr 1
    unfold p
    ring
  rw [he]
  ring

/-- The tail is controlled by comparing with the power r^(-3p) at precisely
the radius where p(r²-1)-1 changes sign. Its weighted integral vanishes. -/
theorem TwoLevelData.outer_comparison (D : TwoLevelData f s h) (hx : UnitRay f x) :
    let p := (n : ℝ) + 2
    ∃ B : ℝ, ∀ r ∈ Ioi (1 : ℝ),
      r ^ (n - 1) * (p * (r ^ 2 - 1) * w f (r • x) -
        coeff p * (V f (r • x) * w f (r • x))) ≤ B * outerKernel p r := by
  intro p
  have hp : 4 ≤ p := D.p_ge
  have hp0 : 0 < p := by linarith
  let z := Real.sqrt (1 + 1 / p)
  have hz : 1 < z := by
    have he : z ^ 2 = 1 + 1 / p := Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ z := Real.sqrt_nonneg _
    nlinarith [one_div_pos.mpr hp0]
  have he : p * (z ^ 2 - 1) = 1 := by
    unfold z
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, mul_one_div, div_self hp0.ne']
  have hqh : 3 * p * h ≤ 1 - s := by
    unfold p
    linarith [D.hp_small, D.s_small]
  refine ⟨z ^ (3 * p) * w f (z • x), fun r hr => ?_⟩
  have hr1 := mem_Ioi.mp hr
  have hr0 := zero_lt_one.trans hr1
  have hw : w f (r • x) ≤ coeff p * (V f (r • x) * w f (r • x)) := by
    rcases (D.law.nonneg (r • x)).eq_or_lt with hz' | hv
    · simp [w, ← hz']
    have hv1 : 1 < V f (r • x) := by
      by_contra! hv'
      exact hr1.not_ge ((hx.level_iff D.law hr0.le).mp ((level_iff_V D.law).mpr ⟨hv, hv'⟩))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (w_nonneg D.law _) (one_le_mul_of_one_le_of_one_le (coeff_ge hp) hv1.le)
  calc
    _ ≤ r ^ (n - 1) * ((p * (r ^ 2 - 1) - 1) * w f (r • x)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw]) (pow_nonneg hr0.le _)
    _ = (r ^ (3 * p) * w f (r • x)) * outerKernel p r := outerKernel_mul D.n_pos hr0 _
    _ ≤ _ := by
      rcases le_total r z with hrz | hzr
      · apply mul_le_mul_of_nonpos_right (D.tail_mono hx hr1.le hrz (by positivity) hqh)
        rw [outerKernel_eq hr0]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by
          have h := mul_le_mul_of_nonneg_left
            (sub_le_sub_left (pow_le_pow_left₀ hr0.le hrz 2) 1) hp0.le
          linarith only [h, he]))
          (Real.rpow_nonneg hr0.le _)
      · apply mul_le_mul_of_nonneg_right (D.tail_mono hx hz.le hzr (by positivity) hqh)
        rw [outerKernel_eq hr0]
        exact mul_nonneg (sub_nonneg.mpr (by
          have h := mul_le_mul_of_nonneg_left
            (sub_le_sub_left (pow_le_pow_left₀ (zero_le_one.trans hz.le) hzr 2) 1) hp0.le
          linarith only [h, he])) (Real.rpow_nonneg hr0.le _)

end BallMoment
end CubeLocal
