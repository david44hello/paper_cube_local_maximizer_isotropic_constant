-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Cosine

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {δ B t : ℝ} {g : Density n}

/-- Eigenvalues for minus the Neumann Laplacian on the cube. -/
def eigen (k : Index n) : ℝ := ∑ i, rate * (k i : ℝ) ^ 2

theorem eigen_nonneg (k : Index n) : 0 ≤ eigen k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg rate_pos.le (sq_nonneg _)

theorem eigen_ge {k : Index n} (hk : k ≠ 0) : rate ≤ eigen k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ k i := by
    change k i ≠ 0 at hi
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  exact (le_mul_of_one_le_right rate_pos.le (one_le_pow₀ h1)).trans
    (Finset.single_le_sum (f := fun j => rate * (k j : ℝ) ^ 2)
      (fun _ _ => mul_nonneg rate_pos.le (sq_nonneg _)) (Finset.mem_univ i))

def damp (t : ℝ) (k : Index n) : ℝ := exp (-eigen k * t)

theorem damp_nonneg (t : ℝ) (k : Index n) : 0 ≤ damp t k := (exp_pos _).le

theorem damp_le_one (ht : 0 ≤ t) (k : Index n) : damp t k ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (eigen_nonneg k)) ht)

theorem damp_prod (t : ℝ) (k : Index n) : damp t k = ∏ i, gauss t (k i) := by
  unfold damp eigen gauss
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem boxMajor_eq (t : ℝ) (k : Index n) :
    boxMajor t k = amplitude k ^ 2 * damp t k := by
  unfold boxMajor major amplitude
  rw [Finset.prod_mul_distrib, Finset.prod_pow, damp_prod]

/-- Energy of the explicit cosine expansion. -/
def energy (g : Density n) (t : ℝ) : ℝ := ∑' k, coeff g k ^ 2 * damp t k

theorem energy_nonneg (g : Density n) (t : ℝ) : 0 ≤ energy g t :=
  tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (damp_nonneg t k)

theorem measurable_energy (g : Density n) : Measurable (energy g) := by
  unfold energy damp
  fun_prop

/-- Data for the perturbation of uniform probability, prior to any heat estimates. -/
structure Data (g : Density n) (δ B : ℝ) : Prop where
  integrable : Integrable g (U n)
  mean : (∫ x, g x ∂U n) = 0
  l1 : (∫ x, |g x| ∂U n) ≤ 4 * δ
  bounded : ∀ᵐ x ∂U n, |g x| ≤ B
  B_nonneg : 0 ≤ B

/-- A common prefactor for the two pointwise estimates. -/
def prefactor (B : ℝ) := max 16 (4 * B)

theorem prefactor_pos (B : ℝ) : 0 < prefactor B :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left ..)

namespace Data

theorem delta_nonneg (h : Data g δ B) : 0 ≤ δ := by
  have hn : 0 ≤ ∫ x, |g x| ∂U n := integral_nonneg fun _ => abs_nonneg _
  linarith [h.l1]

theorem coeff_zero (h : Data g δ B) : coeff g 0 = 0 := by simp [coeff, h.mean]

theorem square_integrable (h : Data g δ B) : Integrable (fun x => g x ^ 2) (U n) := by
  simp only [sq]
  exact h.integrable.mul_bdd h.integrable.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using h.bounded)

theorem l2 (h : Data g δ B) : (∫ x, g x ^ 2 ∂U n) ≤ prefactor B * δ := by
  calc
    _ ≤ ∫ x, |g x| * B ∂U n := by
      refine integral_mono_ae h.square_integrable (h.integrable.abs.mul_const B) ?_
      filter_upwards [h.bounded] with x hx
      change g x ^ 2 ≤ |g x| * B
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ ≤ 4 * δ * B := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right h.l1 h.B_nonneg
    _ = 4 * B * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) h.delta_nonneg

theorem coeff_summable (h : Data g δ B) : Summable (fun k => coeff g k ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (bessel h.integrable h.square_integrable)

theorem energy_summable (h : Data g δ B) (ht : 0 ≤ t) :
    Summable (fun k => coeff g k ^ 2 * damp t k) :=
  .of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (damp_nonneg t k))
    (fun k => mul_le_of_le_one_right (sq_nonneg _) (damp_le_one ht k)) h.coeff_summable

theorem energy_l2 (h : Data g δ B) (ht : 0 ≤ t) : energy g t ≤ prefactor B * δ := by
  refine ((h.energy_summable ht).tsum_le_tsum (fun k =>
    mul_le_of_le_one_right (sq_nonneg _) (damp_le_one ht k)) h.coeff_summable).trans ?_
  exact (h.coeff_summable.tsum_le_of_sum_le (bessel h.integrable h.square_integrable)).trans h.l2

theorem energy_l1 (h : Data g δ B) (ht : 0 < t) (ht' : t ≤ 1) :
    energy g t ≤ prefactor B * (δ ^ 2 * (3 / √t) ^ n) := by
  calc
    _ ≤ ∑' k : Index n, (4 * δ) ^ 2 * boxMajor t k := by
      refine (h.energy_summable ht.le).tsum_le_tsum (fun k => ?_)
        ((summable_boxMajor n ht).mul_left _)
      rw [boxMajor_eq, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (damp_nonneg t _)
      rw [← sq_abs (coeff _ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((coeff_bound h.integrable k).trans
        (mul_le_mul_of_nonneg_right h.l1 (amplitude_nonneg k))) 2
    _ ≤ (4 * δ) ^ 2 * (3 / √t) ^ n := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_boxMajor_le n ht ht') (sq_nonneg _)
    _ = 16 * (δ ^ 2 * (3 / √t) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

theorem short (h : Data g δ B) (ht : 0 < t) (ht' : t ≤ 1) :
    energy g t ≤ prefactor B * min δ (δ ^ 2 * (3 / √t) ^ n) := by
  rw [mul_min_of_nonneg _ _ (prefactor_pos _).le]
  exact le_min (h.energy_l2 ht.le) (h.energy_l1 ht ht')

theorem decay (h : Data g δ B) (ht : 1 ≤ t) :
    energy g t ≤ energy g 1 * exp (-rate * (t - 1)) := by
  unfold energy
  rw [← tsum_mul_right]
  refine (h.energy_summable (zero_le_one.trans ht)).tsum_le_tsum (fun k => ?_)
    ((h.energy_summable zero_le_one).mul_right _)
  by_cases hk : k = 0
  · simp [hk, h.coeff_zero]
  rw [mul_assoc, damp, damp, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr (eigen_ge hk)) (sub_nonneg.mpr ht)])) (sq_nonneg _)

theorem estimates (h : Data g δ B) : Estimates n δ (prefactor B) 3 (energy g) where
  measurable := measurable_energy g
  nonneg := fun t _ => energy_nonneg g t
  short := fun _ ht ht' => h.short ht ht'
  long := by
    intro t ht
    refine (h.decay ht).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    simpa only [sqrt_one, div_one] using h.short zero_lt_one le_rfl

theorem time_integrable (h : Data g δ B) : IntegrableOn (energy g) (Ioi 0) :=
  h.estimates.integrable (prefactor_pos _).le h.delta_nonneg (by norm_num)

theorem time_bound (h : Data g δ B) (hn : 2 ≤ n) :
    (∫ t in Ioi 0, energy g t) ≤ 36 * prefactor B * phi n δ := by
  have he := h.estimates.integral_le hn (prefactor_pos _).le h.delta_nonneg (by norm_num)
  convert he using 1
  ring

end Data
end Heat
end CubeLocal
