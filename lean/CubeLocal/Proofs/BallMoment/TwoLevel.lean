-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment
public import CubeLocal.Proofs.BallMoment.TwoLevel.Polar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

namespace TwoLevelData

variable (D : TwoLevelData f s h)
include D

/-- Integrating the comparison on the normalized rays gives a quantitative
version of the volume estimate with coefficient 2 - 1/(2p). -/
theorem volume_bound :
    ((n : ℝ) + 2) * (vol (L f) - Z f) ≤
      coeff ((n : ℝ) + 2) * ∫ x, V f x * w f x := by
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  have hf := D.law
  have hc : 0 ≤ coeff p := zero_le_one.trans (coeff_ge D.p_ge)
  have hm : Measurable (chi f) := measurable_const.indicator (measurableSet hf)
  have hi : Integrable (chi f) := (integrable_indicator_iff (measurableSet hf)).mpr
    (integrableOn_const (volume_finite D.n_pos hf).ne)
  have hF : Measurable (volumeSide f) := measurable_const.mul hm
  have hG : Measurable (entropySide f) :=
    (measurable_const.mul (w_measurable hf)).add
      (measurable_const.mul ((V_measurable hf).mul (w_measurable hf)))
  have hFi : Integrable (volumeSide f) := hi.const_mul p
  have hGi : Integrable (entropySide f) :=
    ((w_integrable hf).const_mul p).add ((Vw_integrable hf).const_mul (coeff p))
  have hFn (y : Space n) : 0 ≤ volumeSide f y := mul_nonneg hp.le (chi_bounds _ _).1
  have hGn (y : Space n) : 0 ≤ entropySide f y :=
    add_nonneg (mul_nonneg hp.le (w_nonneg hf _))
      (mul_nonneg hc (mul_nonneg (V_nonneg hf _) (w_nonneg hf _)))
  have hle := integral_le_of_unit_rays D.n_pos hf hF hG hFi hGi hFn hGn (fun y hy => by
    have hj := weighted_entropy_integrable D.n_pos hf hy.ne_zero
    exact ⟨D.weighted_volume_integrable hy, hj, D.radial_integral_le hy hj⟩)
  unfold volumeSide entropySide at hle
  have hchi : (∫ y, chi f y) = vol (L f) := by
    unfold chi
    rw [integral_indicator (measurableSet hf), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [integral_const_mul, hchi, integral_add ((w_integrable hf).const_mul _)
    ((Vw_integrable hf).const_mul _), integral_const_mul, integral_const_mul, w_mass hf] at hle
  linarith only [hle]

/-- The volume inequality of (5.1), with no extra moment or regularity assumptions. -/
theorem volume_estimate : VolumeEstimate f :=
  D.volume_bound.trans (mul_le_mul_of_nonneg_right (coeff_lt (by positivity)).le
    (integral_nonneg fun x => mul_nonneg (V_nonneg D.law x) (w_nonneg D.law x)))

theorem volume_strict (hpos : 0 < ∫ x, V f x * w f x) :
    ((n : ℝ) + 2) * (vol (L f) - Z f) < 2 * ∫ x, V f x * w f x :=
  D.volume_bound.trans_lt (mul_lt_mul_of_pos_right (coeff_lt (by positivity)) hpos)

theorem gap_bound :
    gap (unif (L f)) + (1 / (2 * ((n : ℝ) + 2))) * (∫ x, V f x * f x) ≤ gap f := by
  have hf := D.law
  have hv := D.volume_bound
  rw [Vw_mass, ← mul_assoc, ← div_le_iff₀ (Z_pos hf), mul_div_assoc, sub_div,
    div_self (Z_pos hf).ne'] at hv
  have hl := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (body D.n_pos hf).vol_pos (Z_pos hf)))
    (by positivity : 0 ≤ (n : ℝ) + 2)
  rw [gap_identity D.n_pos hf]
  unfold coeff at hv
  linarith only [hl, hv]

theorem gap_strict (hnu : ¬ ∃ K, Body K ∧ f =ᵐ[volume] unif K) :
    gap (unif (L f)) < gap f :=
  gap_strict_unless_uniform D.n_pos D.law D.volume_estimate hnu

theorem gap_equality : gap f = gap (unif (L f)) ↔ f = unif (L f) :=
  gap_eq_iff_uniform_L D.n_pos D.law D.volume_estimate

end TwoLevelData

/-- Lemma 5.1 in the shared normalization. The moment body is the same for
f and w. The convention V=0 off the support implements the paper's Vw=0. -/
theorem lemma_5_1 (hn : 2 ≤ n) (hf : EvenLaw f)
    (hs : 0 < s) (hs' : s ≤ 1 / (16 * ((n : ℝ) + 2)))
    (hh : 0 < h) (hh' : h ≤ 1 / (32 * ((n : ℝ) + 2)))
    (hfit : level f 1 ⊆ dilate (1 + h) (level f s)) :
    Body (L f) ∧
    dilate (Real.exp (-s / ((n : ℝ) + 2))) (level f s) ⊆ L f ∧
    L f ⊆ dilate (1 + 2 * h) (level f 1) ∧
    ((n : ℝ) + 2) * (vol (L f) - Z f) ≤ 2 * (∫ x, V f x * w f x) ∧
    (∀ i j : Fin n, (∫ x in L f, x i * x j) = ∫ x, x i * x j * w f x) ∧
    cov f = (vol (L f) / Z f) • cov (unif (L f)) ∧
    gap f = gap (unif (L f)) + 2 * (∫ x, V f x * f x) -
      ((n : ℝ) + 2) * Real.log (vol (L f) / Z f) ∧
    gap (unif (L f)) ≤ gap f ∧
    (gap f = gap (unif (L f)) ↔ ∃ K, Body K ∧ f =ᵐ[volume] unif K) := by
  have D : TwoLevelData f s h := ⟨hn, hf, hs, hs', hh, hh', hfit⟩
  obtain ⟨hB, hm, hc, hg, hle, he⟩ := comparison D.n_pos hf D.volume_estimate
  exact ⟨hB, D.inclusions.1, D.inclusions.2, D.volume_estimate, hm, hc, hg, hle, he⟩

end BallMoment
end CubeLocal
