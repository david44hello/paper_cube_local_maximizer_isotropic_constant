-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Spectral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {t : ℝ} {g : Density n}

/-- The periodic Gaussian, written as a real cosine series in a period-one variable. -/
def thetaTerm (t z : ℝ) (j : ℕ) := gauss t j * cos (2 * π * z * j)

def theta (t z : ℝ) := 1 + 2 * ∑' j : ℕ, thetaTerm t z (j + 1)

theorem summable_thetaTerm (ht : 0 < t) (z : ℝ) : Summable (thetaTerm t z) := by
  apply (gaussian_series ht).1.of_norm_bounded
  intro j
  rw [thetaTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < gauss t j from exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

private def charTerm (t z : ℝ) (j : ℤ) : ℂ :=
  Complex.exp (((-(rate * t) * (j : ℝ) ^ 2 : ℝ) : ℂ) +
    ((2 * π * z * j : ℝ) : ℂ) * Complex.I)

private theorem char_summable (ht : 0 < t) (z : ℝ) : Summable (charTerm t z) := by
  have h (j : ℤ) : ‖charTerm t z j‖ = exp (-(rate * t) * (j : ℝ) ^ 2) := by
    simp [charTerm, Complex.norm_exp, sq, Complex.mul_re, Complex.mul_im]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> apply (gaussian_series ht).1.of_norm_bounded <;> intro j <;> simp [h, gauss]

private theorem theta_eq_re (ht : 0 < t) (z : ℝ) :
    theta t z = (∑' j, charTerm t z j).re := by
  have hs := char_summable ht z
  have hp (j : ℕ) : (charTerm t z (j : ℤ)).re = thetaTerm t z j := by
    simp [charTerm, Complex.exp_re, thetaTerm, gauss, sq, Complex.mul_re, Complex.mul_im]
  have hm (j : ℕ) : (charTerm t z (-(j : ℤ))).re = thetaTerm t z j := by
    simp [charTerm, Complex.exp_re, thetaTerm, gauss, sq, Complex.mul_re, Complex.mul_im]
  obtain ⟨hs₁, hs₂⟩ := summable_int_iff_summable_nat_and_neg.mp hs
  rw [Summable.tsum_of_nat_of_neg hs₁ hs₂, Complex.sub_re, Complex.add_re,
      Complex.re_tsum hs₁, Complex.re_tsum hs₂]
  simp_rw [hp, hm]
  rw [(summable_thetaTerm ht z).tsum_eq_zero_add]
  have h0 : (charTerm t z 0).re = 1 := by simp [charTerm]
  rw [h0, show thetaTerm t z 0 = 1 by simp [thetaTerm, gauss]]
  unfold theta
  ring

/-- Poisson summation turns the oscillating Fourier series into a sum of positive
Gaussians. This is the reflected-kernel argument, with all constants fixed. -/
theorem theta_reflection (ht : 0 < t) (z : ℝ) :
    theta t z = 1 / (rate * t / π) ^ (1 / 2 : ℝ) *
      ∑' j : ℤ, exp (-π / (rate * t / π) * ((j : ℝ) - z) ^ 2) := by
  let a := rate * t / π
  have ha : 0 < a := div_pos (mul_pos rate_pos ht) pi_pos
  have hπ : π * a = rate * t := by unfold a; field_simp
  have he (j : ℤ) : charTerm t z j =
      Complex.exp (-π * (a : ℂ) * j ^ 2 + 2 * π * (z * Complex.I) * j) := by
    unfold charTerm
    rw [← hπ]
    push_cast
    congr 1
    ring
  rw [theta_eq_re ht]
  simp_rw [he]
  rw [Complex.tsum_exp_neg_quadratic (show 0 < (a : ℂ).re by simpa using ha)]
  have hh : Complex.I * (z * Complex.I) = -(z : ℂ) := by
    rw [mul_left_comm, ← sq, Complex.I_sq, mul_neg_one]
  rw [hh]
  change _ = 1 / a ^ (1 / 2 : ℝ) * ∑' j : ℤ, exp (-π / a * ((j : ℝ) - z) ^ 2)
  have hcast : ((1 / a ^ (1 / 2 : ℝ) * ∑' j : ℤ, exp (-π / a * ((j : ℝ) - z) ^ 2) : ℝ) : ℂ) =
      1 / (a : ℂ) ^ (1 / 2 : ℂ) * ∑' j : ℤ, Complex.exp (-π / (a : ℂ) * (j + -(z : ℂ)) ^ 2) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow ha.le, Complex.ofReal_ofNat, Complex.ofReal_tsum, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_intCast,
      sub_eq_add_neg]
  rw [← hcast, Complex.ofReal_re]

theorem theta_nonneg (ht : 0 < t) (z : ℝ) : 0 ≤ theta t z := by
  rw [theta_reflection ht]
  have hr := rate_pos
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (exp_pos _).le)

theorem interval_reflection (ht : 0 < t) (x y : ℝ) :
    2 * intervalKernel t x y = theta t ((x - y) / 4) + theta t ((x + y + 2) / 4) := by
  have he (j : ℕ) : intervalTerm t x y (j + 1) =
      thetaTerm t ((x - y) / 4) (j + 1) + thetaTerm t ((x + y + 2) / 4) (j + 1) := by
    let a : ℝ := (j + 1 : ℕ)
    have hm : 2 * π * ((x - y) / 4) * a = a * π * (x + 1) / 2 - a * π * (y + 1) / 2 := by ring
    have hp : 2 * π * ((x + y + 2) / 4) * a = a * π * (x + 1) / 2 + a * π * (y + 1) / 2 := by ring
    unfold intervalTerm mode thetaTerm
    rw [hm, hp, cos_sub, cos_add, mul_mul_mul_comm (amp _) _ (amp _) _, ← sq]
    rw [show amp (j + 1) ^ 2 = 2 by simp [amp]]
    unfold a
    ring
  rw [intervalKernel, (summable_intervalTerm ht x y).tsum_eq_zero_add]
  simp_rw [he]
  rw [Summable.tsum_add ((summable_nat_add_iff 1).mpr (summable_thetaTerm ht _))
    ((summable_nat_add_iff 1).mpr (summable_thetaTerm ht _))]
  rw [show intervalTerm t x y 0 = 1 by simp [intervalTerm, gauss]]
  unfold theta
  ring

theorem intervalKernel_nonneg (ht : 0 < t) (x y : ℝ) : 0 ≤ intervalKernel t x y := by
  have he := interval_reflection ht x y
  linarith [theta_nonneg ht ((x - y) / 4), theta_nonneg ht ((x + y + 2) / 4)]

theorem kernel_nonneg (ht : 0 < t) (x y : Space n) : 0 ≤ kernel t x y :=
  Finset.prod_nonneg fun _ _ => intervalKernel_nonneg ht _ _

theorem kernel_mass (ht : 0 < t) (x : Space n) : (∫ y, kernel t x y ∂U n) = 1 := by
  have he (k : Index n) : coeff (fun _ => 1) k = if 0 = k then 1 else 0 := by
    simpa only [wave_zero, coeff] using orthonormal 0 k
  have hp := P_expansion (integrable_const (μ := U n) (1 : ℝ)) ht x
  simp_rw [he] at hp
  simpa [P, damp, eigen] using hp

theorem P_nonneg (ht : 0 < t) (hg : ∀ᵐ y ∂U n, 0 ≤ g y) (x : Space n) : 0 ≤ P t g x := by
  apply integral_nonneg_of_ae
  filter_upwards [hg] with y hy
  exact mul_nonneg hy (kernel_nonneg ht _ _)

/-- Heat regularization preserves nonnegativity of the full density. -/
theorem one_add_P_nonneg (ht : 0 < t) (hg : Integrable g (U n))
    (h : ∀ᵐ y ∂U n, 0 ≤ 1 + g y) (x : Space n) : 0 ≤ 1 + P t g x := by
  have hi : Integrable (kernel t x) (U n) := by
    simpa using integrable_kernel (integrable_const (μ := U n) (1 : ℝ)) ht x
  have he := P_nonneg (g := fun y => 1 + g y) ht h x
  unfold P at he ⊢
  simp_rw [add_mul, one_mul] at he
  rwa [integral_add hi (integrable_kernel hg ht x), kernel_mass ht] at he

end Heat
end CubeLocal
