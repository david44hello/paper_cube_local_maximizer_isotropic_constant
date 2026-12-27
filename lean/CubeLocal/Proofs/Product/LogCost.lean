-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Tail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {b : ℝ}

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x - y := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne',mul_sub y (x/y),mul_div_cancel₀ _ hy.ne',mul_one] at h
  exact h

theorem log_lip {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x-y| := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have ha := abs_nonneg (x-y)
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [log_tangent hq hp, neg_le_abs (x-y), mul_le_mul_of_nonneg_right hx ha]
  · apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [log_tangent hp hq, le_abs_self (x-y), mul_le_mul_of_nonneg_right hy ha]

theorem near_log {q d r : ℝ} (hq : 1/2 ≤ q) (hu : q ≤ 1) (hd : 1/2 ≤ d) (hv : d ≤ 2)
    (hr : r = d ∨ r = 0) :
    q * (Real.log q - Real.log d)^2 ≤ 36 * |q-r| := by
  have hp : 0 ≤ q := by linarith
  have ha := abs_nonneg (q-d)
  have he : |q-d| ≤ 3/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |q-d| ≤ 3 * |q-r| := by
    rcases hr with rfl|rfl
    · linarith
    · rw [sub_zero,abs_of_nonneg hp]; linarith
  calc
    _ ≤ (Real.log q - Real.log d)^2 := mul_le_of_le_one_left (sq_nonneg _) hu
    _ ≤ (2 * |q-d|)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (log_lip hq hd) 2
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left he ha,abs_nonneg (q-r)]

theorem far_log {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hd : 1/2 ≤ d) (hv : d ≤ 2) :
    q * (Real.log q - Real.log d)^2 ≤ 36 * Real.sqrt (2*q) := by
  let t := Real.sqrt (Real.sqrt q)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hu)
  have he : t^2 = Real.sqrt q := Real.sq_sqrt (by positivity)
  have hs : t^4 = q := by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,he,Real.sq_sqrt hq.le]
  have hl : Real.log q = 4*Real.log t := by
    conv_lhs => rw [← hs,Real.log_pow]
    norm_num
  have hd' : |Real.log d| ≤ 2 := by
    have ha := log_lip hd (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [Real.log_one,sub_zero] at ha
    linarith [(show |d-1| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩)]
  have hu' := log_tangent one_pos ht
  rw [Real.log_one] at hu'
  have hle : |t*(Real.log q - Real.log d)| ≤ 6 := by
    rw [hl]
    have h1 := Real.log_nonpos ht.le ht1
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht.le h1
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hd').2 ht.le
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hd').1 ht.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at hb
  calc
    _ = t^2 * (t * (Real.log q - Real.log d))^2 := by rw [← hs]; ring
    _ ≤ t^2 * 6^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ _ := by rw [he]; linarith [Real.sqrt_le_sqrt (show q ≤ 2*q by linarith)]

theorem log_cost (hn : 2 ≤ n) (hf : EvenLaw f) (P : Set (Space n))
    (hl : lo n ≤ b) (hu : b ≤ hi n) (y : Space n) :
    a f y ^ n * (Real.log (a f y ^ n) - Real.log (b^n))^2 ≤
      36 * (err f P b y + rootTail f y) := by
  have hn0 : 0 < n := by omega
  have hq := a_nonneg hn0 hf y
  have hq1 := pow_le_one₀ hq (a_le hn0 hf y) (n := n)
  have hd := b_pow hn hl hu (by omega : n ≤ 2*n+2)
  have hd1 : (1:ℝ)/2 ≤ b^n := by linarith [hd.1]
  have hd2 : b^n ≤ 2 := by linarith [hd.2]
  by_cases hy : y ∈ H f 1
  · have hh : 1/2 ≤ a f y ^ n := by linarith [show 1 ≤ 2 * a f y ^ n from hy]
    have ht : target P (b^n) y = b^n ∨ target P (b^n) y = 0 := by
      by_cases hv : y ∈ P <;> simp [target,hv]
    exact (near_log hh hq1 hd1 hd2 ht).trans
      (by unfold err; linarith [(root_bounds hn0 hf y).1])
  · rcases hq.eq_or_lt with hz|hz
    · simp only [← hz,zero_pow hn0.ne',zero_mul]
      unfold err rootTail
      positivity
    have ht : rootTail f y = Real.sqrt (2 * a f y ^ n) := by
      rw [rootTail,tail,indicator_of_mem hy]
    rw [ht]
    exact (far_log (pow_pos hz _) hq1 hd1 hd2).trans
      (by unfold err; linarith [abs_nonneg (a f y ^ n - target P (b^n) y)])

theorem sq_log_control {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hb : 1/2 ≤ b) (hb1 : b ≤ 2)
    (n : ℕ) :
    (n:ℝ)^2 * ((x^2-b^2)^2/b^2) ≤ 144 * (Real.log (x^n)-Real.log (b^n))^2 := by
  have hb0 : 0 < b := by linarith
  have he : |x-b| ≤ 2 * |Real.log x - Real.log b| := by
    apply abs_le.mpr
    constructor
    · linarith [log_tangent hx hb0,
        mul_le_mul_of_nonneg_left (neg_le_abs (Real.log x - Real.log b)) hb0.le,
        mul_le_mul_of_nonneg_right hb1 (abs_nonneg (Real.log x - Real.log b))]
    · linarith [log_tangent hb0 hx,
        mul_le_mul_of_nonneg_left (le_abs_self (Real.log x - Real.log b)) hx.le,
        mul_le_mul_of_nonneg_right hx1 (abs_nonneg (Real.log x - Real.log b)),
        abs_nonneg (Real.log x - Real.log b)]
  have hv : |(x^2-b^2)/b| ≤ 12 * |Real.log x - Real.log b| := by
    rw [show x^2-b^2 = (x-b)*(x+b) by ring,abs_div,abs_of_pos hb0,abs_mul,abs_of_pos (add_pos hx hb0),
      div_le_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_left (show x+b ≤ 3 by linarith) (abs_nonneg (x-b)),
      mul_le_mul_of_nonneg_right hb (abs_nonneg (Real.log x - Real.log b))]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,div_pow,mul_pow,sq_abs] at hh
  rw [Real.log_pow,Real.log_pow,← mul_sub,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))]

end Product
end CubeLocal
