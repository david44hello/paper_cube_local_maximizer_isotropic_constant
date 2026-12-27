-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic
public import CubeLocal.Proofs.Heat.Kernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ}

/-- The very same uniform probability as in the transport problem. -/
def U (n : ℕ) : Measure (Space n) := law (unif (cube n))

theorem U_eq (n : ℕ) :
    U n = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹) • (volume.restrict (cube n)) := by
  unfold U law unif
  rw [cube_vol]
  have he : (fun x => ENNReal.ofReal ((cube n).indicator (fun _ => (2 ^ n : ℝ)⁻¹) x)) =
      (cube n).indicator (fun _ => ENNReal.ofReal ((2 ^ n : ℝ)⁻¹)) := by
    ext x
    by_cases h : x ∈ cube n <;> simp [h]
  rw [he, withDensity_indicator (show MeasurableSet (cube n) from measurableSet_Icc),
      withDensity_const]

instance (n : ℕ) : IsProbabilityMeasure (U n) := by
  have hv : volume (cube n) = ENNReal.ofReal (2 ^ n : ℝ) := by
    rw [← cube_vol, vol, Measure.real, ENNReal.ofReal_toReal (cube_body n).compact.measure_lt_top.ne]
  constructor
  rw [U_eq, smul_apply, Measure.restrict_apply_univ, hv, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Cosine integral, allowing a signed integer frequency to handle differences. -/
theorem integral_cos_freq (j : ℤ) :
    (∫ x in Icc (-1 : ℝ) 1, cos (j * π * (x + 1) / 2)) = if j = 0 then 2 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  by_cases hj : j = 0
  · simp [hj]; norm_num
  · let c := j * π / 2
    have hc : c ≠ 0 := by
      unfold c
      exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hj) pi_ne_zero) two_ne_zero
    have he (x : ℝ) : j * π * (x + 1) / 2 = c * x + c := by unfold c; ring
    simp_rw [he]
    rw [intervalIntegral.integral_comp_mul_add cos hc, integral_cos,
      show c * (-1) + c = 0 by ring, show c * 1 + c = j * π by unfold c; ring,
      sin_int_mul_pi, sin_zero, sub_zero, smul_zero, ite_eq_right hj]

theorem integral_mode_mul (j k : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, mode j x * mode k x) = if j = k then 2 else 0 := by
  let f (l : ℤ) (x : ℝ) := cos (l * π * (x + 1) / 2)
  have hi (l : ℤ) : IntegrableOn (f l) (Icc (-1) 1) :=
    (show Continuous (f l) by unfold f; fun_prop).continuousOn.integrableOn_Icc
  have he : (fun x => mode j x * mode k x) =
      (fun x => amp j * amp k / 2 * (f (j + k) x + f (j - k) x)) := by
    ext x
    unfold mode f
    push_cast
    rw [show ((j : ℝ) + k) * π * (x + 1) / 2 =
          j * π * (x + 1) / 2 + k * π * (x + 1) / 2 by ring,
        show ((j : ℝ) - k) * π * (x + 1) / 2 =
          j * π * (x + 1) / 2 - k * π * (x + 1) / 2 by ring,
        cos_add, cos_sub]
    ring
  rw [he, integral_const_mul, integral_add (hi _) (hi _)]
  unfold f
  rw [integral_cos_freq, integral_cos_freq]
  by_cases hjk : j = k
  · subst k
    by_cases hj : j = 0
    · norm_num [hj, amp]
    · have hh : (j : ℤ) + j ≠ 0 := by omega
      norm_num [hh, amp, hj, ← sq, sq_sqrt]
  · have hp : (j : ℤ) + k ≠ 0 := by omega
    have hm : (j : ℤ) - k ≠ 0 := by omega
    simp [hp, hm, hjk]

def wave (k : Index n) (x : Space n) : ℝ := ∏ i, mode (k i) (x i)

def amplitude (k : Index n) : ℝ := ∏ i, amp (k i)

theorem amplitude_nonneg (k : Index n) : 0 ≤ amplitude k :=
  Finset.prod_nonneg fun _ _ => amp_nonneg _

theorem norm_wave (k : Index n) (x : Space n) : ‖wave k x‖ ≤ amplitude k := by
  rw [Real.norm_eq_abs, wave, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_mode _ _)

theorem continuous_wave (k : Index n) : Continuous (wave k) := by
  unfold wave mode
  fun_prop

@[simp] theorem wave_zero (x : Space n) : wave 0 x = 1 := by simp [wave]

theorem wave_integrable (k : Index n) : Integrable (wave k) (U n) :=
  Integrable.of_bound (continuous_wave k).aestronglyMeasurable (amplitude k)
    (ae_of_all _ (norm_wave k))

theorem mul_wave_integrable {g : Density n} (hg : Integrable g (U n)) (k : Index n) :
    Integrable (fun x => g x * wave k x) (U n) :=
  hg.mul_bdd (continuous_wave k).aestronglyMeasurable (ae_of_all _ (norm_wave k))

theorem orthonormal (k l : Index n) :
    (∫ x, wave k x * wave l x ∂U n) = if k = l then 1 else 0 := by
  have hc : cube n = Set.univ.pi fun _ : Fin n => Icc (-1 : ℝ) 1 := by
    ext x
    simp [cube, Pi.le_def]
  have hr : (volume : Measure (Space n)).restrict (cube n) =
      Measure.pi (fun _ : Fin n => volume.restrict (Icc (-1 : ℝ) 1)) := by
    rw [hc]
    exact Measure.restrict_pi_pi (fun _ => volume) _
  rw [U_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hr]
  unfold wave
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => mode (k i) x * mode (l i) x)]
  simp_rw [integral_mode_mul]
  by_cases he : k = l
  · simp [he]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero, ite_eq_right he]

def coeff (g : Density n) (k : Index n) : ℝ := ∫ x, g x * wave k x ∂U n

theorem coeff_bound {g : Density n} (hg : Integrable g (U n)) (k : Index n) :
    |coeff g k| ≤ (∫ x, |g x| ∂U n) * amplitude k := by
  rw [coeff, ← Real.norm_eq_abs, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (mul_wave_integrable hg k).norm (hg.abs.mul_const _) ?_)
  intro x
  dsimp only
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_wave k x) (abs_nonneg _)

private def proj (s : Finset (Index n)) (g : Density n) (x : Space n) :=
  ∑ k ∈ s, coeff g k * wave k x

private theorem proj_integrable (s : Finset (Index n)) (g : Density n) :
    Integrable (proj s g) (U n) :=
  integrable_finsetSum _ fun _ _ => (wave_integrable _).const_mul _

private theorem proj_coeff (s : Finset (Index n)) (g : Density n) {k : Index n} (hk : k ∈ s) :
    coeff (proj s g) k = coeff g k := by
  unfold coeff proj
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun l _ =>
      (mul_wave_integrable (wave_integrable l) k).const_mul _)]
  simp_rw [integral_const_mul, orthonormal]
  simp [hk, coeff]

private theorem mul_proj {f : Density n} (hf : Integrable f (U n)) (s : Finset (Index n))
    (g : Density n) :
    Integrable (fun x => f x * proj s g x) (U n) ∧
    (∫ x, f x * proj s g x ∂U n) = ∑ k ∈ s, coeff g k * coeff f k := by
  have hi (k : Index n) := (mul_wave_integrable hf k).const_mul (coeff g k)
  unfold proj
  simp_rw [Finset.mul_sum, mul_left_comm (f _)]
  exact ⟨integrable_finsetSum _ (fun k _ => hi k), by
    rw [integral_finsetSum _ (fun k _ => hi k)]
    simp_rw [integral_const_mul, coeff]⟩

/-- Finite Bessel inequality directly from the square of the residual. -/
theorem bessel {g : Density n} (hg : Integrable g (U n))
    (h₂ : Integrable (fun x => g x ^ 2) (U n)) (s : Finset (Index n)) :
    ∑ k ∈ s, coeff g k ^ 2 ≤ ∫ x, g x ^ 2 ∂U n := by
  obtain ⟨hi, he⟩ := mul_proj hg s g
  obtain ⟨hi', he'⟩ := mul_proj (proj_integrable s g) s g
  have hh : (∫ x, proj s g x * proj s g x ∂U n) = ∑ k ∈ s, coeff g k * coeff g k :=
    he'.trans (Finset.sum_congr rfl fun k hk => by rw [proj_coeff s g hk])
  have h : 0 ≤ ∫ x, g x ^ 2 - 2 * (g x * proj s g x) + proj s g x * proj s g x ∂U n :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (g x - proj s g x)]
  have his : Integrable (fun x => g x ^ 2 - 2 * (g x * proj s g x)) (U n) :=
    h₂.sub (hi.const_mul 2)
  rw [integral_add his hi', integral_sub h₂ (hi.const_mul 2),
      integral_const_mul, he, hh] at h
  simp only [← sq] at h
  linarith

end Heat
end CubeLocal
