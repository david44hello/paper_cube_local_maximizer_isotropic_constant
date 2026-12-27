-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n}

theorem w_Y_pair (f : Density n) (x z : Space n) :
    w (Y f) (pair x z) = (cube n).indicator (fun _ => w f x) z := by
  have hv := (cube_body n).vol_pos
  by_cases hz : z ∈ cube n
  · simp only [w, Y, left_zero, right_zero, unif, indicator_of_mem hz,
      indicator_of_mem (zero_cube _), left_pair, right_pair]
    rw [mul_div_mul_right _ _ (inv_ne_zero hv.ne')]
  · simp [w, hz, unif]

theorem Z_Y (f : Density n) : Z (Y f) = vol (cube n) * Z f := by
  simp [Z,Y,unif,zero_cube,mul_comm]

theorem level_Y (hf : EvenLaw f) (t : ℝ) (v : Double n) :
    v ∈ level (Y f) t ↔ left v ∈ level f t ∧ right v ∈ cube n := by
  have hp := peak_pos hf
  have hv := (cube_body n).vol_pos
  by_cases hz : right v ∈ cube n
  · simp only [level, mem_ofPred_eq, Y, left_zero, right_zero, unif,
      indicator_of_mem (zero_cube _), indicator_of_mem hz, hz, and_true, ← mul_assoc]
    exact mul_le_mul_iff_left₀ (inv_pos.mpr hv)
  · simp only [level, mem_ofPred_eq, Y, left_zero, right_zero, unif, indicator_of_mem (zero_cube _),
      indicator_of_notMem hz, mul_zero, hz, and_false, iff_false, not_le]
    positivity

theorem potential_Y (f : Density n) :
    (∫ v, V (Y f) v * Y f v) = ∫ x, V f x * f x := by
  have he (x z : Space n) : V (Y f) (pair x z) * Y f (pair x z) =
      V f x * f x * unif (cube n) z := by
    by_cases hz : z ∈ cube n <;> simp [V,w_Y_pair,hz,unif,mul_assoc]
  rw [integral_pair]
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => V f x * f x) (unif (cube n)), (cube_body n).evenLaw.mass, mul_one]

theorem entropy_Y (hf : EvenLaw f) :
    entropy (Y f) = entropy f + entropy (unif (cube n)) := by
  rw [entropy_identity (Y_law hf), entropy_identity hf, (cube_body _).entropy,
    potential_Y, Z_Y, Real.log_mul (cube_body _).vol_pos.ne' (Z_pos hf).ne']
  ring

theorem mixed_Y (f : Density n) (i j : Fin n) :
    cov (Y f) (Fin.castAdd n i) (Fin.natAdd n j) = 0 := by
  have he (x z : Space n) : pair x z (Fin.castAdd n i) * pair x z (Fin.natAdd n j) *
      Y f (pair x z) = (x i * f x) * (z j * unif (cube n) z) := by
    rw [Y_pair]
    simp; ring
  have hz : (∫ z, z j * unif (cube n) z) = 0 := by
    have ha := integral_neg_eq_self (μ := volume) (fun z : Space n => z j * unif (cube n) z)
    simp only [Pi.neg_apply, (cube_body n).evenLaw.even, neg_mul, integral_neg] at ha
    linarith
  rw [cov, Matrix.of_apply, integral_pair]
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : Space n => x i * f x) (fun z : Space n => z j * unif (cube n) z), hz, mul_zero]

theorem cov_blocks (hf : EvenLaw f) :
    (cov (Y f)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (cov f) 0 0 (cov (unif (cube n))) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
        cov, Matrix.of_apply]
      rw [integral_pair]
      simp only [Y_pair]
      have h (x z : Space n) : pair x z (Fin.castAdd n i) * pair x z (Fin.castAdd n j) *
          (f x * unif (cube n) z) = (x i * x j * f x) * unif (cube n) z := by
        simp [mul_assoc]
      simp_rw [h]
      rw [Measure.volume_eq_prod, integral_prod_mul (fun x : Space n => x i * x j * f x) (unif (cube n)), (cube_body n).evenLaw.mass, mul_one]
    | inr j => simpa using mixed_Y f i j
  | inr i =>
    cases j with
    | inl j =>
      change cov (Y f) (Fin.natAdd n i) (Fin.castAdd n j) = 0
      rw [← mixed_Y f j i]
      simp only [cov,Matrix.of_apply, mul_comm]
    | inr j =>
      simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        cov, Matrix.of_apply]
      rw [integral_pair]
      simp only [Y_pair]
      have h (x z : Space n) : pair x z (Fin.natAdd n i) * pair x z (Fin.natAdd n j) *
          (f x * unif (cube n) z) = f x * (z i * z j * unif (cube n) z) := by
        simp; ring
      simp_rw [h]
      rw [Measure.volume_eq_prod, integral_prod_mul f (fun z : Space n => z i * z j * unif (cube n) z), hf.mass, one_mul]

theorem gap_Y (hf : EvenLaw f) : gap (Y f) = gap f := by
  have he := congrArg Matrix.det (cov_blocks hf)
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁] at he
  have hq := gap_cube n
  unfold gap at hq ⊢
  rw [entropy_Y hf, he, Real.log_mul (det_pos hf).ne' (det_pos (cube_body n).evenLaw).ne',
    Nat.cast_add]
  linarith only [hq]

def B (f : Density n) := vol (L (Y f)) / vol (cube n)
def p (n : ℕ) : ℝ := (↑(n+n) : ℝ) + 2
def Δ (f : Density n) := (∫ x, V f x * f x) - p n / 2 * Real.log (B f / Z f)

theorem ratio_Y (f : Density n) : vol (L (Y f)) / Z (Y f) = B f / Z f := by
  rw [Z_Y, B, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem product_gap (hn : 0 < n) (hf : EvenLaw f) :
    gap f = gap (unif (L (Y f))) + 2 * Δ f := by
  have h := gap_identity (by omega : 0 < n+n) (Y_law hf)
  rw [gap_Y hf, potential_Y, ratio_Y] at h
  unfold Δ p
  linarith only [h]

theorem delta_nonneg (hn : 0 < n) (hf : EvenLaw f) (hv : VolumeEstimate (Y f)) :
    0 ≤ Δ f := by
  have h := gap_le (by omega : 0 < n+n) (Y_law hf) hv
  rw [gap_Y hf] at h
  linarith only [h, product_gap hn hf]

end Product
end CubeLocal
