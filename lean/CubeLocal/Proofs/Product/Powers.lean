-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Entropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {P : Set (Space n)} {x y b : ℝ}

theorem pow_three (hn : 2 ≤ n) (hx : 0 ≤ x) (hu : x ≤ 1) {k : ℕ} (hk : k ≤ 2*n+2) :
    1 - x^k ≤ 3 * (1-x^n) := by
  have hle := pow_le_pow_of_le_one hx hu (show k ≤ n*3 by omega)
  rw [pow_mul] at hle
  nlinarith [mul_nonneg (sq_nonneg (1-x^n)) (show 0 ≤ 2+x^n by positivity)]

theorem power_lip (hn : 2 ≤ n) (hx : 0 ≤ x) (hxy : x ≤ y) (hu : y ≤ 2) :
    y^(n+2)-x^(n+2) ≤ 12 * (y^n-x^n) := by
  rcases (hx.trans hxy).eq_or_lt with he|he
  · simp [← he, show x = 0 from le_antisymm (hxy.trans he.ge) hx,zero_pow (by omega : n ≠ 0)]
  have hp := pow_three hn (div_nonneg hx he.le) ((div_le_one he).mpr hxy)
    (by omega : n+2 ≤ 2*n+2)
  have hs := mul_le_mul_of_nonneg_left hp (pow_nonneg he.le (n+2))
  rw [div_pow,div_pow, mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ he.ne'),
    mul_left_comm, mul_sub (y^(n+2)), mul_one, pow_add, mul_comm (y^n),mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ he.ne')] at hs
  have hl := pow_le_pow_left₀ hx hxy n
  nlinarith only [hs, mul_nonneg (show 0 ≤ 4-y^2 by nlinarith) (sub_nonneg.mpr hl),hl,pow_add y n 2]

theorem abs_power_lip (hn : 2 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2) (hy' : y ≤ 2) :
    |x^(n+2)-y^(n+2)| ≤ 12 * |x^n-y^n| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h _)),neg_sub]
    linarith [power_lip hn hx h hy',neg_le_abs (x^n-y^n)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))]
    linarith [power_lip hn hy h hx',le_abs_self (x^n-y^n)]

theorem mass_difference (hn : 2 ≤ n) (hf : EvenLaw f) (hP : Body P)
    (hl : lo n ≤ b) (hu : b ≤ hi n) :
    |Z f - b^(n+2)*vol P| ≤ 12 * E₀ f P b := by
  have hn0 : 0 < n := by omega
  have hb := (lo_pos hn).trans_le hl
  have hb' : b ≤ 2 := by
    have := (b_pow hn hl hu (by omega : 1 ≤ 2*n+2)).2
    rw [pow_one] at this
    linarith
  have hi : Integrable (target P (b^(n+2))) :=
    (integrable_indicator_iff hP.compact.measurableSet).mpr
      (integrableOn_const hP.compact.measure_lt_top.ne)
  have hi' := height_integrable hn0 hf
  have he : b^(n+2) * vol P = ∫ y, target P (b^(n+2)) y := by
    rw [target, integral_indicator_const _ hP.compact.measurableSet,smul_eq_mul,mul_comm];rfl
  rw [he,← height_mass hn0 hf, ← integral_sub hi' hi, E₀, ← integral_const_mul]
  apply le_trans (abs_integral_le_integral_abs)
  apply integral_mono (hi'.sub hi).abs ((section_variation hn0 hf hP hb).1.const_mul _)
  intro y
  have h1 := a_nonneg hn0 hf y
  have h2 := (a_le hn0 hf y).trans (by norm_num : (1:ℝ) ≤ 2)
  change |a f y ^ (n+2) - target P (b^(n+2)) y| ≤ 12 * err f P b y
  by_cases hy : y ∈ P
  · simpa [target,err,hy] using abs_power_lip hn h1 hb.le h2 hb'
  · simpa [target,err,hy,zero_pow hn0.ne'] using
      abs_power_lip hn h1 (le_refl (0:ℝ)) h2 (by norm_num)

/-- On a high section the loss is bounded by a difference of powers. -/
theorem high_cost (hn : 2 ≤ n) (hx : 0 < x) (hx1 : x ≤ 1)
    (hb : 0 < b) (hbx : b ≤ x) (hy : 0 < y) (hu : y ≤ x^(2*n+2)) :
    x^(n+2) ≤ x^(n+2) * (min y (b^(2*n+2))/y) + 3 * |x^n-b^n| := by
  have hp := pow_three hn (div_nonneg hb.le hx.le) ((div_le_one hx).mpr hbx)
    (le_refl (2*n+2))
  have hm : (b/x)^(2*n+2) ≤ min y (b^(2*n+2))/y := by
    rw [le_div_iff₀ hy]
    apply le_min
    · exact mul_le_of_le_one_left hy.le
        (pow_le_one₀ (div_nonneg hb.le hx.le) ((div_le_one hx).mpr hbx))
    · apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (b/x)^(2*n+2))).trans
      rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')]
  have hsub := sub_nonneg.mpr (pow_le_one₀ (div_nonneg hb.le hx.le)
    ((div_le_one hx).mpr hbx) (n := 2*n+2))
  calc
    _ ≤ x^(n+2)*(min y (b^(2*n+2))/y) + x^(n+2)*(1-(b/x)^(2*n+2)) := by
      linarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg hx.le (n+2))]
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ x^n * (1-(b/x)^(2*n+2)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hx1 (by omega)) hsub
        _ ≤ x^n * (3*(1-(b/x)^n)) := mul_le_mul_of_nonneg_left hp (pow_nonneg hx.le _)
        _ ≤ _ := by
          rw [mul_left_comm,mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hx.ne')]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

/-- On a low section the extra cost comes from the radial potential. -/
theorem low_cost (n : ℕ) (hx : 0 < x) (hx1 : x ≤ 1) (hxb : x < b)
    (hy : 0 < y) {r : ℝ}
    (hr : r = -Real.log y + p n * Real.log x) (hr' : 0 ≤ r) :
    x^(n+2) ≤ (b^n)⁻¹ * y + |x^n-b^n| + x^(n+2)*r := by
  have hb := hx.trans hxb
  have hl := log_tangent hy (pow_pos hx (2*n+2))
  rw [Real.log_pow] at hl
  push_cast at hl
  rw [p_eq] at hr
  have h1 : x^(2*n+2) - y ≤ x^(2*n+2) * r := by rw [hr];linarith
  have h2 : x^(n+2) * (x^n) - y ≤ x^(n+2) * r * (b^n) := by
    rw [← pow_add,show n+2+n = 2*n+2 by omega]
    apply h1.trans
    rw [show 2*n+2 = n+2+n by omega,pow_add,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxb.le _) (by positivity)
  have h3 := pow_le_pow_of_le_one hx.le hx1 (show n ≤ n+2 by omega)
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx.le hxb.le _)),neg_sub,
    ← div_eq_inv_mul]
  have h4 := mul_le_mul_of_nonneg_right h3
    (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxb.le n))
  have hp : (x^(n+2) - (b^n-x^n) - x^(n+2)*r) ≤ y / b^n :=
    (le_div_iff₀ (pow_pos hb _)).mpr (by linarith only [h2,h4,sq_nonneg (b^n-x^n)])
  linarith only [hp]

end Product
end CubeLocal
