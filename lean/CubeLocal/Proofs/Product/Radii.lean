-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Box

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n}

def e (n : ℕ) : Space n := fun _ => 1
def factor (f : Density n) (x : Space n) := rho (Y f) (pair x (e n))
def A (f : Density n) (x : Space n) :=
  p n * ∫ t in Ioc (0:ℝ) 1, t^(2*n+1) * w f (t • x)
def push (f : Density n) (x : Space n) := factor f x • x

theorem norm_e (hn : 0 < n) : ‖e n‖ = 1 := by
  refine le_antisymm ((cube_norm _).mp ((mem_cube_iff _).mpr (by simp [e]))) ?_
  simpa [e] using norm_le_pi_norm (e n) ⟨0,hn⟩

theorem pair_ne (hn : 0 < n) (x : Space n) : pair x (e n) ≠ 0 := by
  intro h
  have he := congrArg (fun v => ‖right v‖) h
  simp [norm_e hn] at he

theorem factor_pos (hn : 0 < n) (hf : EvenLaw f) (x : Space n) : 0 < factor f x :=
  rho_pos (by omega : 0 < n+n) (Y_law hf) (pair_ne hn x)

theorem factor_mem (hn : 0 < n) (hf : EvenLaw f) (x : Space n) {t : ℝ} (ht : 0 ≤ t) :
    pair (t • x) (t • e n) ∈ L (Y f) ↔ t ≤ factor f x := by
  rw [pair_smul]
  exact smul_mem_iff (by omega) (Y_law hf) (pair_ne hn x) ht

theorem A_eq (hn : 0 < n) (hf : EvenLaw f) (x : Space n) :
    A f x = factor f x ^ (2*n+2) := by
  have hu := rho_rpow (by omega : 0 < n+n) (Y_law hf) (pair_ne hn x)
  have he : (↑(n+n):ℝ) + 2 = ((2*n+2:ℕ):ℝ) := by push_cast; ring
  have he' : (↑(n+n):ℝ) + 2 - 1 = ((2*n+1:ℕ):ℝ) := by push_cast; ring
  rw [he', he, Real.rpow_natCast] at hu
  unfold A factor
  rw [hu, p, he]
  congr 1
  rw [← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  have hm : t • e n ∈ cube n ↔ t ≤ 1 := by
    rw [cube_norm, norm_smul,Real.norm_of_nonneg ht0.le,norm_e hn,mul_one]
  dsimp only
  rw [← pair_smul,w_Y_pair,Real.rpow_natCast]
  by_cases h : t ≤ 1 <;> simp [hm,h]

theorem w_contract (hf : EvenLaw f) (x : Space n) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    w f x ≤ w f (t • x) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [zero_smul,w_zero hf]; exact w_le_one hf _
  rcases hu.eq_or_lt with rfl|hu
  · simp
  exact (Real.self_le_rpow_of_le_one (w_nonneg hf _) (w_le_one hf _) hu.le).trans
    (w_smul hf _ ht hu)

theorem factor_bounds (hn : 0 < n) (hf : EvenLaw f) (x : Space n) :
    w f x ≤ factor f x ^ (2*n+2) ∧ factor f x ≤ 1 := by
  have hi : IntegrableOn (fun t : ℝ => t^(2*n+1)) (Ioc 0 1) :=
    ((continuous_id.pow _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hw : IntegrableOn (fun t : ℝ => t^(2*n+1) * w f (t • x)) (Ioc 0 1) := by
    apply hi.mono'
    · exact ((measurable_id.pow_const _).mul
        ((w_measurable hf).comp (continuous_id.smul continuous_const).measurable)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ht0 := pow_nonneg ht.1.le (2*n+1)
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (w_nonneg hf _))]
    exact mul_le_of_le_one_right ht0 (w_le_one hf _)
  have hu := setIntegral_mono_on hw hi measurableSet_Ioc
    (fun t ht => mul_le_of_le_one_right (pow_nonneg ht.1.le _) (w_le_one hf _))
  have hl := setIntegral_mono_on (hi.mul_const (w f x)) hw measurableSet_Ioc
    (fun t ht => mul_le_mul_of_nonneg_left (w_contract hf x ht.1.le ht.2) (pow_nonneg ht.1.le _))
  have he : p n * (∫ t in Ioc (0:ℝ) 1, t^(2*n+1)) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,
      zero_pow (by omega : 2*n+1+1 ≠ 0),sub_zero,p_eq]
    push_cast
    field_simp
    ring
  rw [integral_mul_const] at hl
  constructor
  · rw [← A_eq hn hf,A]
    simpa only [← mul_assoc,he,one_mul] using mul_le_mul_of_nonneg_left hl (p_pos n).le
  · by_contra! hh
    have hm : A f x ≤ 1 := (mul_le_mul_of_nonneg_left hu (p_pos n).le).trans_eq he
    rw [A_eq hn hf] at hm
    exact (one_lt_pow₀ hh (by omega : 2*n+2 ≠ 0)).not_ge hm

theorem factor_measurable (hn : 0 < n) (hf : EvenLaw f) : Measurable (factor f) := by
  apply measurable_of_Ici
  intro t
  by_cases ht : 0 ≤ t
  · have hc : Continuous (fun x : Space n => pair (t • x) (t • e n)) :=
      continuous_pair.comp (by fun_prop : Continuous (fun x : Space n => (t • x, t • e n)))
    rw [show factor f ⁻¹' Ici t = (fun x : Space n => pair (t • x) (t • e n)) ⁻¹' L (Y f)
      from Set.ext fun x => (factor_mem hn hf x ht).symm]
    exact (BallMoment.measurableSet (Y_law hf)).preimage hc.measurable
  · rw [show factor f ⁻¹' Ici t = univ from Set.eq_univ_of_forall fun x =>
        (lt_of_not_ge ht).le.trans (factor_pos hn hf x).le]
    exact MeasurableSet.univ

end Product
end CubeLocal
