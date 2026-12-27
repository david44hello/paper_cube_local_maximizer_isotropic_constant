-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.TwoLevel.Kernels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

/-- The indicator used before passing to uniform probability. -/
def chi (f : Density n) : Density n := (L f).indicator (fun _ => 1)

def volumeSide (f : Density n) : Density n := fun y => ((n : ℝ) + 2) * chi f y

def entropySide (f : Density n) : Density n := fun y =>
  ((n : ℝ) + 2) * w f y + coeff ((n : ℝ) + 2) * (V f y * w f y)

def weighted (g : Density n) (x : Space n) (k : ℕ) (r : ℝ) := r ^ k * g (r • x)

theorem chi_bounds (f : Density n) (x : Space n) : 0 ≤ chi f x ∧ chi f x ≤ 1 := by
  by_cases hx : x ∈ L f <;> simp [chi, hx]

theorem weighted_chi (hn : 0 < n) (hf : EvenLaw f) (hx : x ≠ 0) (k : ℕ) :
    IntegrableOn (weighted (chi f) x k) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), weighted (chi f) x k r) =
        ∫ r in Ioc (0 : ℝ) (rho f x), r ^ k := by
  let T := Ioc (0 : ℝ) (rho f x)
  have hi : IntegrableOn (fun r => r ^ k) T := (continuous_id.pow k).integrableOn_Ioc
  have heq : EqOn (T.indicator (fun r => r ^ k)) (weighted (chi f) x k) (Ioi 0) := by
    intro r hr
    have hr0 := mem_Ioi.mp hr
    have hrt : r ∈ T ↔ r • x ∈ L f := by
      rw [smul_mem_iff hn hf hx hr0.le]
      exact and_iff_right hr0
    by_cases h : r ∈ T
    · simp [weighted, chi, h, hrt.mp h]
    · simp [weighted, chi, h, mt hrt.mpr h]
  have hm : MeasurableSet T := measurableSet_Ioc
  refine ⟨((integrable_indicator_iff hm).mpr hi).integrableOn.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq.symm, setIntegral_indicator hm,
    inter_eq_right.mpr (show T ⊆ Ioi 0 from Ioc_subset_Ioi_self)]

/-- On each ray the correction involving the (n+2)-moment integrates to zero. -/
theorem weighted_moment (hn : 0 < n) (hf : EvenLaw f) (hx : x ≠ 0) :
    IntegrableOn (weighted (w f) x (n + 1)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), weighted (chi f) x (n + 1) r) =
      (∫ r in Ioi (0 : ℝ), weighted (w f) x (n + 1) r) := by
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  have he (r : ℝ) : r ^ (n + 1) = r ^ (p - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    congr 1
    unfold p
    ring
  constructor
  · unfold weighted
    simp only [he]
    exact ray_integrable hn hf hx
  rw [(weighted_chi hn hf hx _).2]
  simp only [weighted, he]
  rw [(kernel_Ioc hp (rho_pos hn hf hx).le).2, div_eq_iff hp.ne', mul_comm _ p]
  exact rho_rpow hn hf hx

/-- Subtract the moment correction before the signed comparison. -/
def radialDiff (f : Density n) (x : Space n) (r : ℝ) :=
  (weighted (volumeSide f) x (n - 1) r - weighted (entropySide f) x (n - 1) r) -
  ((n : ℝ) + 2) * (weighted (chi f) x (n + 1) r - weighted (w f) x (n + 1) r)

theorem radialDiff_eq (hn : 0 < n) (f : Density n) (x : Space n) (r : ℝ) :
    let p := (n : ℝ) + 2
    radialDiff f x r = r ^ (n - 1) * (p * (1 - r ^ 2) * (chi f (r • x) - w f (r • x)) -
      coeff p * (V f (r • x) * w f (r • x))) := by
  intro p
  have he : r ^ (n + 1) = r ^ (n - 1) * r ^ 2 := by rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
  simp only [radialDiff, weighted, volumeSide, entropySide, he, p]
  ring

namespace TwoLevelData

variable (D : TwoLevelData f s h)
include D

theorem radialDiff_nonpos (hx : UnitRay f x) (hi : IntegrableOn (radialDiff f x) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), radialDiff f x r) ≤ 0 := by
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  have hi₁ := hi.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hi₂ := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂]
  apply add_nonpos
  · obtain ⟨A, hA⟩ := D.inner_comparison hx
    calc
      _ ≤ ∫ r in Ioc (0 : ℝ) 1, A * innerKernel n r := by
        refine setIntegral_mono_on hi₁ ((integral_innerKernel n).1.const_mul A) measurableSet_Ioc ?_
        intro r hr
        rw [radialDiff_eq D.n_pos, ← innerKernel_eq D.n_pos]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.1.le _)
        refine le_trans ?_ (hA r hr)
        exact sub_le_sub (mul_le_mul_of_nonneg_left
          (sub_le_sub (chi_bounds f _).2 le_rfl)
          (mul_nonneg hp.le (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2)))) le_rfl
      _ = 0 := by rw [integral_const_mul, (integral_innerKernel n).2, mul_zero]
  · obtain ⟨B, hB⟩ := D.outer_comparison hx
    calc
      _ ≤ ∫ r in Ioi (1 : ℝ), B * outerKernel p r := by
        refine setIntegral_mono_on hi₂ ((integral_outerKernel hp).1.const_mul B) measurableSet_Ioi ?_
        intro r hr
        rw [radialDiff_eq D.n_pos]
        refine le_trans ?_ (hB r hr)
        have hr1 := (mem_Ioi.mp hr).le
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hr1) _)
        have hneg := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (one_le_pow₀ hr1 (n := 2))))
          (chi_bounds f (r • x)).1
        unfold p at hneg
        linarith only [hneg]
      _ = 0 := by rw [integral_const_mul, (integral_outerKernel hp).2, mul_zero]

theorem weighted_volume_integrable (hx : UnitRay f x) :
    IntegrableOn (weighted (volumeSide f) x (n - 1)) (Ioi 0) := by
  have hchi := (weighted_chi D.n_pos D.law hx.ne_zero (n - 1)).1
  refine (hchi.const_mul ((n : ℝ) + 2)).congr (Eventually.of_forall fun r => ?_)
  unfold weighted volumeSide
  ring

theorem radial_integral_le (hx : UnitRay f x)
    (hi : IntegrableOn (weighted (entropySide f) x (n - 1)) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), weighted (volumeSide f) x (n - 1) r) ≤
    (∫ r in Ioi (0 : ℝ), weighted (entropySide f) x (n - 1) r) := by
  have hchi := weighted_chi D.n_pos D.law hx.ne_zero
  have hv := D.weighted_volume_integrable hx
  obtain ⟨hw, he⟩ := weighted_moment D.n_pos D.law hx.ne_zero
  have hm := (hchi (n + 1)).1
  have hd := D.radialDiff_nonpos hx ((hv.sub hi).sub ((hm.sub hw).const_mul _))
  unfold radialDiff at hd
  have heq := integral_sub (hv.sub hi) ((hm.sub hw).const_mul ((n : ℝ) + 2))
  simp only [Pi.sub_apply] at heq
  rw [heq, integral_sub hv hi, integral_const_mul, integral_sub hm hw, he,
    sub_self, mul_zero, sub_zero] at hd
  exact sub_nonpos.mp hd

end TwoLevelData

end BallMoment
end CubeLocal
