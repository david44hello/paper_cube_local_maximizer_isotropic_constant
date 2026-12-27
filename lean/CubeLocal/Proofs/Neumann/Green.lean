-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import CubeLocal.Proofs.Heat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

/-- Scalar functions are on the original coordinate space, but fluxes carry
the Euclidean norm, as required by the cost. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {f g : Density n}

def partialD (f : Density n) (i : Fin n) (x : Space n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def grad (f : Density n) (x : Space n) : Vec n :=
  WithLp.toLp 2 fun i => partialD f i x

theorem continuous_partialD (hf : ContDiff ℝ 1 f) (i : Fin n) : Continuous (partialD f i) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_grad (hf : ContDiff ℝ 1 f) : Continuous (grad f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_partialD hf i)

theorem hasDerivAt_slice (hf : ContDiff ℝ 1 f) (i : Fin n) (x : Space n) :
    HasDerivAt (f ∘ Function.update x i) (partialD f i x) (x i) :=
  ((hf.differentiable one_ne_zero x).hasFDerivAt).comp_hasDerivAt_of_eq _
    (hasDerivAt_update x i (x i)) (by simp)

theorem partialD_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin n) (x : Space n) :
    partialD (fun y => f y * g y) i x = partialD f i x * g x + f x * partialD g i x := by
  have h := (hasDerivAt_slice hf i x).mul (hasDerivAt_slice hg i x)
  simpa only [Function.comp_apply, Function.update_eq_self] using
    (hasDerivAt_slice (hf.mul hg) i x).unique h

/-- Divergence theorem on Q with vanishing normal components, normalized by U. -/
theorem integral_div_zero (F : Fin n → Density n) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i x, x i = -1 ∨ x i = 1 → F i x = 0) :
    (∫ x, ∑ i, partialD (F i) i x ∂U n) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    let a : Space (m + 1) := fun _ => -1
    let b : Space (m + 1) := fun _ => 1
    have hi : IntegrableOn (fun x => ∑ i, partialD (F i) i x) (Icc a b) :=
      (continuous_finsetSum _ fun i _ => continuous_partialD (hF i) i).continuousOn.integrableOn_Icc
    have he := integral_divergence_of_hasFDerivAt_off_countable' a b
      (by intro i; change (-1 : ℝ) ≤ 1; norm_num) F (fun i => fderiv ℝ (F i)) ∅
      countable_empty (fun i => (hF i).continuous.continuousOn)
      (fun x _ i => ((hF i).differentiable one_ne_zero x).hasFDerivAt) hi
    have htop (i : Fin (m+1)) (y : Space m) : F i (i.insertNth (b i) y) = 0 :=
      hface i _ (.inr (by simp [b]))
    have hbot (i : Fin (m+1)) (y : Space m) : F i (i.insertNth (a i) y) = 0 :=
      hface i _ (.inl (by simp [a]))
    have hz : (∫ x in cube (m + 1), ∑ i, partialD (F i) i x) = 0 := by
      simp only [htop, hbot, integral_zero, sub_zero, Finset.sum_const_zero] at he
      exact he
    rw [U_eq, integral_smul_measure, hz, smul_zero]

def dMode (j : ℕ) (u : ℝ) : ℝ :=
  -amp j * sin (j * π * (u + 1) / 2) * (j * π / 2)

theorem mode_deriv (j : ℕ) (u : ℝ) : HasDerivAt (mode j) (dMode j u) u := by
  have hd : HasDerivAt (fun v : ℝ => j * π * (v + 1) / 2) (j * π / 2) u := by
    simpa using (((hasDerivAt_id' u).add_const 1).const_mul ((j : ℝ) * π)).div_const 2
  convert hd.cos.const_mul (amp j) using 1
  · rfl
  unfold dMode
  ring

theorem dMode_deriv (j : ℕ) (u : ℝ) :
    HasDerivAt (dMode j) (-(rate * (j : ℝ) ^ 2) * mode j u) u := by
  have hd : HasDerivAt (fun v : ℝ => j * π * (v + 1) / 2) (j * π / 2) u := by
    simpa using (((hasDerivAt_id' u).add_const 1).const_mul ((j : ℝ) * π)).div_const 2
  convert (hd.sin.const_mul (-amp j)).mul_const ((j : ℝ) * π / 2) using 1
  · rfl
  unfold rate mode
  ring

theorem dMode_face (j : ℕ) {u : ℝ} (hu : u = -1 ∨ u = 1) : dMode j u = 0 := by
  rcases hu with rfl | rfl
  · simp [dMode]
  · rw [dMode, show j * π * (1 + 1) / 2 = j * π by ring, sin_nat_mul_pi, mul_zero, zero_mul]

theorem smooth_wave (k : Index n) : ContDiff ℝ 1 (wave k) := by
  unfold wave mode
  fun_prop

def rest (k : Index n) (i : Fin n) (x : Space n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, mode (k j) (x j)

theorem rest_update (k : Index n) (i : Fin n) (x : Space n) (u : ℝ) :
    rest k i (Function.update x i u) = rest k i x := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem wave_eq (k : Index n) (i : Fin n) (x : Space n) :
    wave k x = mode (k i) (x i) * rest k i x :=
  (Finset.mul_prod_erase _ (fun j => mode (k j) (x j)) (Finset.mem_univ i)).symm

theorem wave_partial (k : Index n) (i : Fin n) (x : Space n) :
    partialD (wave k) i x = dMode (k i) (x i) * rest k i x := by
  have h := hasDerivAt_slice (smooth_wave k) i x
  have he : wave k ∘ Function.update x i = fun u => mode (k i) u * rest k i x := by
    ext u
    rw [Function.comp_apply, wave_eq k i, Function.update_self, rest_update]
  rw [he] at h
  exact h.unique ((mode_deriv _ _).mul_const _)

theorem smooth_wave_partial (k : Index n) (i : Fin n) :
    ContDiff ℝ 1 (partialD (wave k) i) := by
  rw [show partialD (wave k) i = _ from funext (wave_partial k i)]
  unfold dMode rest mode
  fun_prop

theorem wave_partial_face (k : Index n) (i : Fin n) (x : Space n)
    (hx : x i = -1 ∨ x i = 1) : partialD (wave k) i x = 0 := by
  rw [wave_partial, dMode_face _ hx, zero_mul]

theorem wave_second (k : Index n) (i : Fin n) (x : Space n) :
    partialD (partialD (wave k) i) i x = -(rate * (k i : ℝ) ^ 2) * wave k x := by
  have h := hasDerivAt_slice (smooth_wave_partial k i) i x
  have he : partialD (wave k) i ∘ Function.update x i =
      fun u => dMode (k i) u * rest k i x := by
    ext u
    rw [Function.comp_apply, wave_partial, Function.update_self, rest_update]
  rw [he] at h
  rw [wave_eq k i x, ← mul_assoc]
  exact h.unique ((dMode_deriv _ _).mul_const _)

theorem wave_laplacian (k : Index n) (x : Space n) :
    ∑ i, partialD (partialD (wave k) i) i x = -eigen k * wave k x := by
  simp_rw [wave_second, ← Finset.sum_mul, Finset.sum_neg_distrib, eigen]

/-- Green's identity for the cosine modes against arbitrary C¹ tests. -/
theorem green (hf : ContDiff ℝ 1 f) (k : Index n) :
    (∫ x, ⟪grad (wave k) x, grad f x⟫_ℝ ∂U n) = eigen k * coeff f k := by
  let F (i : Fin n) (x : Space n) := partialD (wave k) i x * f x
  have hs (i : Fin n) : ContDiff ℝ 1 (F i) := (smooth_wave_partial k i).mul hf
  have he := integral_div_zero F hs (fun i x hx => by
    unfold F
    rw [wave_partial_face k i x hx,
      zero_mul])
  have hw (x : Space n) : ∑ i, partialD (F i) i x =
      ⟪grad (wave k) x, grad f x⟫_ℝ - eigen k * (f x * wave k x) := by
    unfold F
    simp_rw [partialD_mul (smooth_wave_partial k _) hf, Finset.sum_add_distrib,
      ← Finset.sum_mul, wave_laplacian]
    rw [PiLp.inner_apply]
    have hi (i : Fin n) : ⟪grad (wave k) x i, grad f x i⟫_ℝ =
        partialD (wave k) i x * partialD f i x := by
      change ⟪partialD (wave k) i x, partialD f i x⟫_ℝ = _
      simp [mul_comm]
    simp_rw [hi]
    ring
  have hi := continuous_integrable_U ((continuous_grad (smooth_wave k)).inner
    (𝕜 := ℝ) (continuous_grad hf))
  have hj := (mul_wave_integrable (continuous_integrable_U hf.continuous) k).const_mul (eigen k)
  simp_rw [hw] at he
  rw [integral_sub hi hj, integral_const_mul] at he
  exact sub_eq_zero.mp he

end Neumann
end CubeLocal
