-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Dynamic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann


/-- A classical Hamilton–Jacobi subsolution in velocity form for the total
squared displacement convention. D is the time derivative of F. -/
structure Subsolution {n : ℕ} (F D : Curve n) : Prop where
  space : ∀ t, 0 < t → ContDiff ℝ 1 (F t)
  time : ∀ t, 0 < t → ∀ x, HasDerivAt (fun u => F u x) (D t x) t
  joint : ∀ t, 0 < t → ∀ x, ContinuousAt (Function.uncurry F) (t,x)
  jointD : ∀ t, 0 < t → ∀ x, ContinuousAt (Function.uncurry D) (t,x)
  hj : ∀ t, 0 < t → ∀ x v, D t x + ⟪v, grad (F t) x⟫_ℝ ≤ ‖v‖ ^ 2

variable {n : ℕ} {t : ℝ} {F D G E : Curve n}

/-- Elementary Hopf–Lax cost with a source at y. -/
def cone (y : Space n) (b t : ℝ) (x : Space n) : ℝ := cost (x,y) / t - b

def coneD (y : Space n) (t : ℝ) (x : Space n) : ℝ := -cost (x,y) / t ^ 2

theorem cone_space (y : Space n) (b t : ℝ) : ContDiff ℝ 1 (cone y b t) := by
  unfold cone cost sqNorm
  fun_prop

theorem cone_partial (y : Space n) (b t : ℝ) (i : Fin n) (x : Space n) :
    partialD (cone y b t) i x = 2 * (x i - y i) / t := by
  let c := ∑ j ∈ Finset.univ.erase i, (x j - y j) ^ 2
  have he : cone y b t ∘ Function.update x i = fun u => ((u - y i) ^ 2 + c) / t - b := by
    ext u
    unfold cone cost sqNorm
    simp only [Function.comp_apply, Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hr : (∑ j ∈ Finset.univ.erase i, (Function.update x i u j - y j) ^ 2) = c := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hr]
  have h := hasDerivAt_slice (cone_space y b t) i x
  rw [he] at h
  have hd := (((((hasDerivAt_id' (x i)).sub_const (y i)).pow 2).add_const c).div_const t).sub_const b
  simpa using h.unique hd

theorem cone_subsolution (y : Space n) (b : ℝ) : Subsolution (cone y b) (coneD y) where
  space := fun t _ => cone_space y b t
  time := by
    intro t ht x
    have hh := ((hasDerivAt_const t (cost (x,y))).div (hasDerivAt_id' t) ht.ne').sub_const b
    simpa [cone, coneD] using hh
  joint := by
    intro t ht x
    unfold Function.uncurry cone cost sqNorm
    fun_prop (disch := exact ht.ne')
  jointD := by
    intro t ht x
    unfold Function.uncurry coneD cost sqNorm
    fun_prop (disch := exact pow_ne_zero _ ht.ne')
  hj := by
    intro t ht x v
    have h₁ : ⟪v, grad (cone y b t) x⟫_ℝ =
        ∑ i, v i * (2 * (x i - y i) / t) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ⟪v i, partialD (cone y b t) i x⟫_ℝ = _
      rw [cone_partial]
      simp [mul_comm]
    have h₂ : ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [sq]
    rw [h₁, h₂, coneD, cost, sqNorm, ← Finset.sum_neg_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    dsimp only
    field_simp
    nlinarith [sq_nonneg (v i * t - (x i - y i))]

/-- A smooth binary minimum. Its derivative is a convex combination and
its approximation error is bounded independently of the two arguments. -/
def soft (r a b : ℝ) := (a + b - √((a-b)^2 + r^2)) / 2

def mix (r a b : ℝ) := (1 - (a-b) / √((a-b)^2 + r^2)) / 2

theorem soft_bounds {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    min a b - r ≤ soft r a b ∧ soft r a b ≤ min a b := by
  have h₁ := Real.sqrt_le_sqrt (show (a-b)^2 ≤ (a-b)^2 + r^2 by linarith [sq_nonneg r])
  rw [Real.sqrt_sq_eq_abs] at h₁
  have h₂ : √((a-b)^2 + r^2) ≤ |a-b| + r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs (a-b), mul_nonneg (abs_nonneg (a-b)) hr.le]
  unfold soft
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂
    constructor <;> linarith
  · rw [min_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂
    constructor <;> linarith

theorem mix_bounds {r : ℝ} (hr : 0 < r) (a b : ℝ) : mix r a b ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 < √((a-b)^2 + r^2) := by positivity
  have h := Real.sqrt_le_sqrt (show (a-b)^2 ≤ (a-b)^2 + r^2 by linarith [sq_nonneg r])
  rw [Real.sqrt_sq_eq_abs] at h
  have hi : |(a-b) / √((a-b)^2 + r^2)| ≤ 1 := by
    rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
  unfold mix
  constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]

theorem soft_deriv {r : ℝ} (hr : 0 < r) {a b : ℝ → ℝ} {a' b' : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun u => soft r (a u) (b u))
      (mix r (a t) (b t) * a' + (1 - mix r (a t) (b t)) * b') t := by
  have hs := ((((ha.sub hb).pow 2).add_const (r ^ 2)).sqrt (by dsimp; positivity))
  convert ((ha.add hb).sub hs).div_const 2 using 1
  · rfl
  · unfold mix
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring

def combine (r : ℝ) (F G : Curve n) : Curve n := fun t x => soft r (F t x) (G t x)

def combineD (r : ℝ) (F G D E : Curve n) : Curve n := fun t x =>
  mix r (F t x) (G t x) * D t x + (1 - mix r (F t x) (G t x)) * E t x

private theorem combine_space {r : ℝ} (hr : 0 < r) (hf : ContDiff ℝ 1 (F t))
    (hg : ContDiff ℝ 1 (G t)) : ContDiff ℝ 1 (combine r F G t) := by
  exact ((hf.add hg).sub ((((hf.sub hg).pow 2).add contDiff_const).sqrt
    (fun x => by dsimp; positivity))).div_const _

theorem grad_combine {r : ℝ} (hr : 0 < r) (hf : ContDiff ℝ 1 (F t))
    (hg : ContDiff ℝ 1 (G t)) (x : Space n) :
    grad (combine r F G t) x =
      mix r (F t x) (G t x) • grad (F t) x +
        (1 - mix r (F t x) (G t x)) • grad (G t) x := by
  ext i
  have h := soft_deriv hr (hasDerivAt_slice hf i x) (hasDerivAt_slice hg i x)
  have he := (hasDerivAt_slice (combine_space hr hf hg) i x).unique h
  simp only [Function.comp_apply, Function.update_eq_self] at he
  exact he

theorem Subsolution.combine_soft (h : Subsolution F D) (k : Subsolution G E)
    {r : ℝ} (hr : 0 < r) : Subsolution (combine r F G) (combineD r F G D E) where
  space := fun t ht => combine_space hr (h.space t ht) (k.space t ht)
  time := fun t ht x => soft_deriv hr (h.time t ht x) (k.time t ht x)
  joint := by
    intro t ht x
    have hf := h.joint t ht x
    have hg := k.joint t ht x
    exact ((hf.add hg).sub ((((hf.sub hg).pow 2).add continuousAt_const).sqrt)).div_const _
  jointD := by
    intro t ht x
    have hf := h.joint t ht x
    have hg := k.joint t ht x
    have hm : ContinuousAt (fun p : ℝ × Space n => mix r (F p.1 p.2) (G p.1 p.2)) (t,x) := by
      exact (continuousAt_const.sub ((hf.sub hg).div
        ((((hf.sub hg).pow 2).add continuousAt_const).sqrt) (by dsimp; positivity))).div_const _
    exact (hm.mul (h.jointD t ht x)).add ((continuousAt_const.sub hm).mul (k.jointD t ht x))
  hj := by
    intro t ht x v
    rw [grad_combine hr (h.space t ht) (k.space t ht), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, combineD]
    have hm := mix_bounds hr (F t x) (G t x)
    linarith [mul_le_mul_of_nonneg_left (h.hj t ht x v) hm.1,
      mul_le_mul_of_nonneg_left (k.hj t ht x v) (sub_nonneg.mpr hm.2)]

end Neumann
end CubeLocal
