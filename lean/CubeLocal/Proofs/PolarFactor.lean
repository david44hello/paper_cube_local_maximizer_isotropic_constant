-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open Matrix

private lemma of_apply_mulVec {n : ℕ} (f : Space n →ₗ[ℝ] Space n) (x : Space n) :
    (Matrix.of fun i j => f (Pi.single j (1 : ℝ)) i).mulVec x = f x := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_apply, Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  conv_rhs => rw [hx]
  rw [map_sum]
  ext i
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma mulVec_piSingle_one {n : ℕ} (A : Mat n) (i j : Fin n) :
    A.mulVec (Pi.single j (1 : ℝ)) i = A i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_apply, hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma mat_eq_of_mulVec {n : ℕ} {A B : Mat n}
    (h : ∀ x : Space n, A.mulVec x = B.mulVec x) : A = B := by
  ext i j
  rw [← mulVec_piSingle_one A i j, ← mulVec_piSingle_one B i j, h]

private lemma dotProduct_mulVec_left {n : ℕ} (A : Mat n) (x y : Space n) :
    (A.mulVec x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sqNorm_eq_dotProduct {n : ℕ} (x : Space n) :
    sqNorm x = x ⬝ᵥ x := by
  simp only [sqNorm, dotProduct, sq]

private lemma transpose_eq_of_isHermitian {n : ℕ} {A : Mat n} (hA : A.IsHermitian) :
    Aᵀ = A := by
  ext i j
  have h := congrFun (congrFun hA.eq i) j
  simpa using h

section
open scoped MatrixOrder

private lemma posSemidef_sqrt_exists {n : ℕ} (M : Mat n) :
    ∃ S : Mat n, S.PosSemidef ∧ S * S = Mᵀ * M := by
  have hMt : Mᴴ = Mᵀ := by
    ext i j
    simp
  have hA_psd : (Mᵀ * M).PosSemidef := by
    rw [← hMt]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  have hA_nonneg : (0 : Mat n) ≤ Mᵀ * M := Matrix.nonneg_iff_posSemidef.mpr hA_psd
  refine ⟨CFC.sqrt (Mᵀ * M), ?_, ?_⟩
  · exact Matrix.nonneg_iff_posSemidef.mp (by simp [CFC.sqrt_nonneg])
  · simp [CFC.sqrt_mul_sqrt_self, hA_nonneg]

end

theorem polar_of_frame {n : ℕ} (B : Frame n) :
    ∃ O : Frame n, ortho O ∧ ∃ S : Mat n, S.PosSemidef ∧
      (∀ x : Space n, O (B x) = S.mulVec x) ∧
      (∀ x y : Space n, (O x) ⬝ᵥ (O y) = x ⬝ᵥ y) := by
  let M : Mat n := Matrix.of fun i j => B (Pi.single j (1 : ℝ)) i
  let Minv : Mat n := Matrix.of fun i j => B.symm (Pi.single j (1 : ℝ)) i
  have hM : ∀ x : Space n, M.mulVec x = B x :=
    fun x => of_apply_mulVec B.toLinearMap x
  have hMinv : ∀ x : Space n, Minv.mulVec x = B.symm x :=
    fun x => of_apply_mulVec B.symm.toLinearMap x
  have hMMinv : M * Minv = 1 := by
    apply mat_eq_of_mulVec
    intro x
    rw [← Matrix.mulVec_mulVec, hMinv, hM, B.apply_symm_apply, Matrix.one_mulVec]
  have hMinvM : Minv * M = 1 := by
    apply mat_eq_of_mulVec
    intro x
    rw [← Matrix.mulVec_mulVec, hM, hMinv, B.symm_apply_apply, Matrix.one_mulVec]
  obtain ⟨S, hS_psd, hS_sq⟩ := posSemidef_sqrt_exists M
  have hSt : Sᵀ = S := transpose_eq_of_isHermitian hS_psd.isHermitian
  let Omat : Mat n := S * Minv
  have hOtO : Omatᵀ * Omat = 1 := by
    calc Omatᵀ * Omat
        = (S * Minv)ᵀ * (S * Minv) := rfl
      _ = Minvᵀ * Sᵀ * (S * Minv) := by rw [Matrix.transpose_mul]
      _ = Minvᵀ * (S * S) * Minv := by rw [hSt]; simp only [mul_assoc]
      _ = Minvᵀ * (Mᵀ * M) * Minv := by rw [hS_sq]
      _ = (Minvᵀ * Mᵀ) * (M * Minv) := by simp only [mul_assoc]
      _ = (M * Minv)ᵀ * (M * Minv) := by rw [← Matrix.transpose_mul]
      _ = 1ᵀ * 1 := by rw [hMMinv]
      _ = 1 := by rw [Matrix.transpose_one, mul_one]
  have hTM : (Minv * Minvᵀ) * (Mᵀ * M) = 1 := by
    calc (Minv * Minvᵀ) * (Mᵀ * M)
        = Minv * (Minvᵀ * Mᵀ) * M := by simp only [mul_assoc]
      _ = Minv * (M * Minv)ᵀ * M := by rw [← Matrix.transpose_mul]
      _ = Minv * 1ᵀ * M := by rw [hMMinv]
      _ = Minv * M := by rw [Matrix.transpose_one, mul_one]
      _ = 1 := hMinvM
  have hMT : (Mᵀ * M) * (Minv * Minvᵀ) = 1 := by
    calc (Mᵀ * M) * (Minv * Minvᵀ)
        = Mᵀ * (M * Minv) * Minvᵀ := by simp only [mul_assoc]
      _ = Mᵀ * 1 * Minvᵀ := by rw [hMMinv]
      _ = Mᵀ * Minvᵀ := by rw [mul_one]
      _ = (Minv * M)ᵀ := by rw [← Matrix.transpose_mul]
      _ = 1ᵀ := by rw [hMinvM]
      _ = 1 := Matrix.transpose_one
  have hTSS : (Minv * Minvᵀ) * (S * S) = 1 := by rw [hS_sq, hTM]
  have hSST : (S * S) * (Minv * Minvᵀ) = 1 := by rw [hS_sq, hMT]
  have hTS : (Minv * Minvᵀ) * S = S * (Minv * Minvᵀ) := by
    calc (Minv * Minvᵀ) * S
        = ((Minv * Minvᵀ) * S) * 1 := (mul_one _).symm
      _ = ((Minv * Minvᵀ) * S) * ((S * S) * (Minv * Minvᵀ)) := by rw [hSST]
      _ = ((Minv * Minvᵀ) * (S * S)) * (S * (Minv * Minvᵀ)) := by simp only [mul_assoc]
      _ = 1 * (S * (Minv * Minvᵀ)) := by rw [hTSS]
      _ = S * (Minv * Minvᵀ) := one_mul _
  have hOOt : Omat * Omatᵀ = 1 := by
    calc Omat * Omatᵀ
        = (S * Minv) * (S * Minv)ᵀ := rfl
      _ = (S * Minv) * (Minvᵀ * Sᵀ) := by rw [Matrix.transpose_mul]
      _ = (S * Minv) * (Minvᵀ * S) := by rw [hSt]
      _ = (S * (Minv * Minvᵀ)) * S := by simp only [mul_assoc]
      _ = ((Minv * Minvᵀ) * S) * S := by rw [← hTS]
      _ = (Minv * Minvᵀ) * (S * S) := by rw [mul_assoc]
      _ = 1 := hTSS
  let O : Frame n :=
    { toFun := Omat.mulVec
      map_add' := fun x y => by simp [Matrix.mulVec_add]
      map_smul' := fun r x => by simp [Matrix.mulVec_smul]
      invFun := Omatᵀ.mulVec
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
      right_inv := fun x => by
        rw [Matrix.mulVec_mulVec, hOOt, Matrix.one_mulVec] }
  have hO : ∀ x : Space n, O x = Omat.mulVec x := fun _ => rfl
  have hOdot : ∀ x y : Space n, (O x) ⬝ᵥ (O y) = x ⬝ᵥ y := by
    intro x y
    rw [hO, hO, dotProduct_mulVec_left, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
  have hOortho : ortho O := by
    intro x
    rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct]
    exact hOdot x x
  have hOB : ∀ x : Space n, O (B x) = S.mulVec x := by
    intro x
    rw [hO, ← hM, Matrix.mulVec_mulVec]
    change (S * Minv * M).mulVec x = S.mulVec x
    rw [mul_assoc, hMinvM, mul_one]
  exact ⟨O, hOortho, S, hS_psd, hOB, hOdot⟩

end CubeLocal
