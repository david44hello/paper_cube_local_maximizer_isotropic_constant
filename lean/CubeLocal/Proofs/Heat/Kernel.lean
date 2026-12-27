-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SumIntegralComparisons
public import CubeLocal.Proofs.Heat.Split

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {t : ℝ}

/-- Normalization of the cosine basis for dx/2 on [-1,1]. -/
def amp (j : ℕ) : ℝ := if j = 0 then 1 else √2

def mode (j : ℕ) (x : ℝ) : ℝ := amp j * cos (j * π * (x + 1) / 2)

def gauss (t : ℝ) (j : ℕ) : ℝ := exp (-(rate * t) * (j : ℝ) ^ 2)

def major (t : ℝ) (j : ℕ) : ℝ := amp j ^ 2 * gauss t j

theorem amp_nonneg (j : ℕ) : 0 ≤ amp j := by unfold amp; split <;> positivity

theorem abs_mode (j : ℕ) (x : ℝ) : |mode j x| ≤ amp j := by
  rw [mode, abs_mul, abs_of_nonneg (amp_nonneg _)]
  exact mul_le_of_le_one_right (amp_nonneg _) (abs_cos_le_one _)

@[simp] theorem mode_zero (x : ℝ) : mode 0 x = 1 := by simp [mode, amp]

theorem major_nonneg (t : ℝ) (j : ℕ) : 0 ≤ major t j :=
  mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem major_succ (t : ℝ) (j : ℕ) : major t (j + 1) = 2 * gauss t (j + 1) := by
  simp [major, amp, sq_sqrt]

/-- Compare the Gaussian series starting at one with the integral on the positive axis. -/
theorem gaussian_series (ht : 0 < t) :
    Summable (gauss t) ∧ (∑' j : ℕ, gauss t (j + 1)) ≤ √(π / (rate * t)) / 2 := by
  have hb := mul_pos rate_pos ht
  let f (x : ℝ) := exp (-(rate * t) * x ^ 2)
  have hanti : AntitoneOn f (Ici 0) := by
    intro a ha b _ hab
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ha hab 2) (by linarith))
  have hi : IntegrableOn f (Ioi 0) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun _ _ => (exp_pos _).le
  rw [← integral_gaussian_Ioi]
  exact ⟨hanti.summable_of_integrableOn_Ioi_zero hi hn, hanti.tsum_add_one_le_integral hi hn⟩

theorem summable_major (ht : 0 < t) : Summable (major t) := by
  rw [← summable_nat_add_iff 1]
  simp only [major_succ]
  exact ((summable_nat_add_iff 1).mpr (gaussian_series ht).1).mul_left _

theorem major_eq (ht : 0 < t) :
    (∑' j, major t j) = 1 + 2 * ∑' j : ℕ, gauss t (j + 1) := by
  rw [(summable_major ht).tsum_eq_zero_add]
  simp only [major_succ, tsum_mul_left]
  simp [major, amp, gauss]

theorem gauss_succ (t : ℝ) (j : ℕ) :
    gauss t (j + 1) = exp (-(π ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t) / 4) := by
  unfold gauss rate
  congr 1
  ring

/-- The explicit dimension-free interval constant C₀ = 3. -/
theorem interval_series_le (ht : 0 < t) (ht' : t ≤ 1) :
    1 + 2 * (∑' j : ℕ, exp (-(π ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t) / 4)) ≤ 3 / √t := by
  have hs := (gaussian_series ht).2
  simp_rw [← gauss_succ]
  have hm : √(π / (rate * t)) ≤ 2 / √t := by
    rw [Real.sqrt_le_iff, div_pow, sq_sqrt ht.le]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (mul_pos rate_pos ht) ht]
    have : π ≤ 2 ^ 2 * rate := by unfold rate; nlinarith [pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right this ht.le]
  have h1 : 1 ≤ 1 / √t := by
    rw [le_div_iff₀ (sqrt_pos.mpr ht), one_mul]
    exact (Real.sqrt_le_sqrt ht').trans_eq Real.sqrt_one
  calc
    _ ≤ 1 / √t + 2 / √t := add_le_add h1 (by linarith)
    _ = _ := by ring

theorem tsum_major_le (ht : 0 < t) (ht' : t ≤ 1) :
    (∑' j, major t j) ≤ 3 / √t := by
  rw [major_eq ht]
  simp_rw [gauss_succ]
  exact interval_series_le ht ht'

def intervalTerm (t x y : ℝ) (j : ℕ) : ℝ := mode j x * mode j y * gauss t j

def intervalKernel (t x y : ℝ) : ℝ := ∑' j, intervalTerm t x y j

theorem norm_term (t x y : ℝ) (j : ℕ) : ‖intervalTerm t x y j‖ ≤ major t j := by
  rw [intervalTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < gauss t j from exp_pos _),
      major, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_mode _ _) (abs_mode _ _) (abs_nonneg _)
    (amp_nonneg _)) (exp_pos _).le

theorem summable_intervalTerm (ht : 0 < t) (x y : ℝ) : Summable (intervalTerm t x y) :=
  (summable_major ht).of_norm_bounded (norm_term t x y)

theorem intervalKernel_le (ht : 0 < t) (ht' : t ≤ 1) (x y : ℝ) :
    |intervalKernel t x y| ≤ 3 / √t := by
  have hs := (summable_intervalTerm ht x y).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (norm_term t x y) (summable_major ht)).trans (tsum_major_le ht ht'))

/-- The tensor product kernel, relative to the product of uniform probabilities. -/
def kernel (t : ℝ) (x y : Space n) : ℝ := ∏ i, intervalKernel t (x i) (y i)

theorem kernel_le (ht : 0 < t) (ht' : t ≤ 1) (x y : Space n) :
    |kernel t x y| ≤ (3 / √t) ^ n := by
  rw [kernel, Finset.abs_prod]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |intervalKernel t (x i) (y i)|)
    (g := fun _ => 3 / √t) (fun _ _ => abs_nonneg _) (fun _ _ => intervalKernel_le ht ht' _ _)

abbrev Index (n : ℕ) := Fin n → ℕ

def boxMajor (t : ℝ) (k : Index n) : ℝ := ∏ i, major t (k i)

theorem boxMajor_nonneg (t : ℝ) (k : Index n) : 0 ≤ boxMajor t k :=
  Finset.prod_nonneg fun _ _ => major_nonneg _ _

/-- Dominate any finite family of frequencies by the rectangular family of its projections. -/
theorem sum_boxMajor_le (ht : 0 < t) (s : Finset (Index n)) :
    ∑ k ∈ s, boxMajor t k ≤ (∑' j, major t j) ^ n := by
  let r (i : Fin n) := s.image fun k => k i
  have hsub : s ⊆ Fintype.piFinset r := by
    intro k hk
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨k, hk, rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => boxMajor_nonneg t k)).trans ?_
  unfold boxMajor
  rw [← Finset.prod_univ_sum r (fun _ => major t)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ∑ j ∈ r i, major t j)
    (g := fun _ => ∑' j, major t j) (fun _ _ => Finset.sum_nonneg fun _ _ => major_nonneg _ _)
    (fun i _ => (summable_major ht).sum_le_tsum (r i) (fun j _ => major_nonneg _ j))

theorem summable_boxMajor (n : ℕ) (ht : 0 < t) : Summable (boxMajor (n := n) t) :=
  summable_of_sum_le (boxMajor_nonneg _) (sum_boxMajor_le ht)

theorem tsum_boxMajor_le (n : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    (∑' k : Index n, boxMajor t k) ≤ (3 / √t) ^ n :=
  ((summable_boxMajor n ht).tsum_le_of_sum_le (sum_boxMajor_le ht)).trans
    (pow_le_pow_left₀ (tsum_nonneg (major_nonneg t)) (tsum_major_le ht ht') _)

end Heat
end CubeLocal
