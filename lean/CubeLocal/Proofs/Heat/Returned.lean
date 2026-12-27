-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Positive

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {δ M : ℝ} {z : Density n}

/-- The mean-zero perturbation corresponding to a Lebesgue density on Q. Its values
outside the cube do not matter in the integrals against U. -/
def perturbation (z : Density n) (x : Space n) := 2 ^ n * z x - 1

theorem integral_U (f : Density n) :
    (∫ x, f x ∂U n) = ∫ x, f x * unif (cube n) x := by
  have he : (fun x => f x * unif (cube n) x) =
      (cube n).indicator (fun x => f x * (2 ^ n : ℝ)⁻¹) := by
    ext x
    unfold unif
    rw [cube_vol]
    by_cases hx : x ∈ cube n <;> simp [hx]
  rw [he, integral_indicator (show MeasurableSet (cube n) from measurableSet_Icc),
    integral_mul_const, U_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_comm]

theorem ae_cube (n : ℕ) : ∀ᵐ x ∂U n, x ∈ cube n := by
  rw [U_eq]
  exact Measure.ae_smul_measure (ae_restrict_mem (show MeasurableSet (cube n) from measurableSet_Icc)) _

theorem perturbation_eq (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x) :
    (fun x => perturbation z x * unif (cube n) x) =ᵐ[volume] fun x => z x - unif (cube n) x := by
  filter_upwards [hz] with x hx
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  unfold perturbation unif at *
  rw [cube_vol] at hx ⊢
  by_cases hc : x ∈ cube n
  · rw [indicator_of_mem hc]
    field_simp
  · rw [indicator_of_notMem hc] at hx ⊢
    simp [le_antisymm (by simpa using hx.2) hx.1]

theorem perturbation_bounds (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x) :
    ∀ᵐ x ∂U n, 0 ≤ 1 + perturbation z x ∧ 1 + perturbation z x ≤ M := by
  have hu : ∀ᵐ x ∂U n, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x := by
    rw [U_eq]
    exact Measure.ae_smul_measure (ae_restrict_of_ae hz) _
  filter_upwards [hu, ae_cube n] with x hx hc
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨hl, hr⟩ := hx
  rw [unif, cube_vol, indicator_of_mem hc, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm] at hr
  unfold perturbation
  constructor <;> linarith [mul_nonneg h2.le hl]

theorem perturbation_l1 (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x) :
    (∫ x, |perturbation z x| ∂U n) = 2 * tv z (unif (cube n)) := by
  rw [integral_U, tv, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply integral_congr_ae
  filter_upwards [perturbation_eq hz] with x hx
  have hu : 0 ≤ unif (cube n) x := indicator_nonneg (fun _ _ => by
    rw [cube_vol]; positivity) _
  change perturbation z x * unif (cube n) x = z x - unif (cube n) x at hx
  rw [← hx, abs_mul, abs_of_nonneg hu]

/-- Direct interface to §9.1. The density domination includes support on Q. -/
theorem perturbation_data (hM : 1 ≤ M) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x) (htv : tv z (unif (cube n)) ≤ 2 * δ) :
    Data (perturbation z) δ (max 1 (M - 1)) := by
  have hu : (∫ x, unif (cube n) x) = 1 := by
    simpa using (integral_U (n := n) (fun _ => 1)).symm
  have hzi : Integrable z := by
    by_contra hh
    exact zero_ne_one ((integral_undef hh).symm.trans hm)
  have hui : Integrable (unif (cube n)) := by
    by_contra hh
    exact zero_ne_one ((integral_undef hh).symm.trans hu)
  have hb : ∀ᵐ x ∂U n, |perturbation z x| ≤ max 1 (M - 1) := by
    filter_upwards [perturbation_bounds hz] with x hx
    rw [abs_le]
    constructor <;> linarith [le_max_left (1 : ℝ) (M - 1), le_max_right (1 : ℝ) (M - 1)]
  refine ⟨?_, ?_, ?_, hb, le_max_of_le_right (sub_nonneg.mpr hM)⟩
  · rw [U_eq]
    exact (((hzi.const_mul (2 ^ n : ℝ)).integrableOn.sub
      (integrableOn_const (cube_body n).compact.measure_lt_top.ne)).smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_U, integral_congr_ae (perturbation_eq hz), integral_sub hzi hui, hm, hu, sub_self]
  · rw [perturbation_l1 hz]
    linarith

/-- The explicit upper bound obtained by returning the exterior mass in §9.1. -/
def returnedFactor (n : ℕ) : ℝ :=
  exp 1 + exp 1 * (1 + 1 / (n : ℝ)) ^ (2 * n) + 1

def uniformFactor : ℝ := exp 1 + exp 3 + 1

theorem returnedFactor_le (hn : 2 ≤ n) : returnedFactor n ≤ uniformFactor := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp : (1 + 1 / (n : ℝ)) ^ (2 * n) ≤ exp 2 := by
    calc
      _ ≤ exp (1 / (n : ℝ)) ^ (2 * n) := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using add_one_le_exp (1 / (n : ℝ))
      _ = exp 2 := by
        rw [← Real.exp_natCast_mul]
        push_cast
        congr 1
        field_simp
  unfold returnedFactor uniformFactor
  have he : exp 1 * exp 2 = exp 3 := by rw [← exp_add]; norm_num
  linarith [mul_le_mul_of_nonneg_left hp (exp_pos 1).le]

theorem returned_data (hn : 2 ≤ n) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ returnedFactor n * unif (cube n) x)
    (htv : tv z (unif (cube n)) ≤ 2 * δ) :
    Data (perturbation z) δ (max 1 (uniformFactor - 1)) := by
  refine perturbation_data (by unfold uniformFactor; linarith [exp_pos 1, exp_pos 3]) hm ?_ htv
  filter_upwards [hz] with x hx
  have hu : 0 ≤ unif (cube n) x := indicator_nonneg (fun _ _ => by
    rw [cube_vol]; positivity) _
  exact ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right (returnedFactor_le hn) hu)⟩

/-- Absolute, independent of dimension, δ and the density. -/
def timeConstant : ℝ := 36 * prefactor (max 1 (uniformFactor - 1))

theorem timeConstant_pos : 0 < timeConstant :=
  mul_pos (by norm_num) (prefactor_pos _)

theorem returned_time_bound (hn : 2 ≤ n) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ returnedFactor n * unif (cube n) x)
    (htv : tv z (unif (cube n)) ≤ 2 * δ) :
    (∫ t in Ioi 0, ∫ x, perturbation z x * P t (perturbation z) x ∂U n) ≤
      timeConstant * phi n δ :=
  ((returned_data hn hm hz htv).pairing_bound hn).2

end Heat
end CubeLocal
