-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic
public import CubeLocal.Proofs.Body

@[expose] public section
noncomputable section
namespace CubeLocal

theorem isotropic_iff {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)} (hk : Body K) :
    (isotropicConstant K ≤ 1 / Real.sqrt 12 ↔ 12 ^ n * (cov (unif K)).det ≤ vol K ^ 2) ∧
    (isotropicConstant K = 1 / Real.sqrt 12 ↔ vol K ^ 2 = 12 ^ n * (cov (unif K)).det) := by
  have hp : 2*n ≠ 0 := by omega
  have hD := (RadialGap.cov_posDef hk).det_pos
  have hv := pow_pos hk.vol_pos 2
  have hq := div_pos hD hv
  have hx : 0 ≤ isotropicConstant K := Real.rpow_nonneg hq.le _
  have hy : 0 ≤ 1 / Real.sqrt 12 := by positivity
  have ha : isotropicConstant K ^ (2*n) = (cov (unif K)).det / vol K ^ 2 :=
    Real.rpow_inv_natCast_pow hq.le hp
  have hb : (1 / Real.sqrt 12) ^ (2*n) = (1:ℝ) / 12 ^ n := by
    rw [one_div, inv_pow, pow_mul, Real.sq_sqrt (by norm_num), one_div]
  constructor
  · rw [← pow_le_pow_iff_left₀ hx hy hp, ha, hb, div_le_div_iff₀ hv (by positivity)]
    simp [mul_comm]
  · rw [← pow_left_inj₀ hx hy hp, ha, hb, div_eq_div_iff hv.ne' (by positivity)]
    simp [mul_comm, eq_comm]

end CubeLocal
