-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import CubeLocal.Proofs.Neumann.Action
public import CubeLocal.Proofs.Neumann.Envelope

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

variable {n : ℕ} {g f : Density n} {δ B t : ℝ} {F D : Curve n}

theorem continuous_mul_integrable (hf : Continuous f) (hg : Integrable g (U n)) :
    Integrable (fun x => f x * g x) (U n) := by
  obtain ⟨C, hC⟩ := (cube_body n).compact.exists_bound_of_continuousOn hf.continuousOn
  exact hg.bdd_mul hf.aestronglyMeasurable ((ae_cube n).mono fun x hx => hC x hx)

theorem Subsolution.continuousD (h : Subsolution F D) (ht : 0 < t) : Continuous (D t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (h.jointD t ht x).comp (show ContinuousAt (fun y => (t,y)) x by fun_prop)

/-- Differentiate the integral of a space-time test against a fixed L¹ weight.
The local dominating function is supplied by compactness on a positive time slab. -/
theorem Subsolution.weighted_deriv (h : Subsolution F D)
    (ht : 0 < t) (hg : Integrable g (U n)) :
    HasDerivAt (fun s => ∫ x, F s x * g x ∂U n) (∫ x, D t x * g x ∂U n) t := by
  let I := Icc (t / 2) (t + 1)
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hp (s : ℝ) (hs : s ∈ I) : 0 < s := (half_pos ht).trans_le hs.1
  have hd : ContinuousOn (Function.uncurry D) (I ×ˢ cube n) :=
    fun p hq => (h.jointD p.1 (hp p.1 hq.1) p.2).continuousWithinAt
  have hc : IsCompact (I ×ˢ cube n) := isCompact_Icc.prod (cube_body n).compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => F s x * g x) (F' := fun s x => D s x * g x)
    (bound := fun x => C * ‖g x‖) hI ?_
    (continuous_mul_integrable (h.space t ht).continuous hg)
    (continuous_mul_integrable (h.continuousD ht) hg).aestronglyMeasurable
    ?_ (hg.norm.const_mul C) ?_).2
  · filter_upwards [hI] with s hs
    exact (continuous_mul_integrable (h.space s (hp s hs)).continuous hg).aestronglyMeasurable
  · filter_upwards [ae_cube n] with x hx
    intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (s,x) ⟨hs,hx⟩) (norm_nonneg _)
  · exact ae_of_all _ fun x s hs => (h.time s (hp s hs) x).mul_const _

theorem Subsolution.time_deriv (h : Subsolution F D) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, F s x ∂U n) (∫ x, D t x ∂U n) t := by
  simpa only [mul_one] using h.weighted_deriv ht (integrable_const (μ := U n) (1 : ℝ))

/-- The weak equation with a moving test function. -/
theorem moment_deriv (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    (hS : Subsolution F D) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, F s x * rho h.integrable s x ∂U n)
      ((∫ x, D t x * rho h.integrable t x ∂U n) +
        (∫ x, ⟪flux g t x, grad (F t) x⟫_ℝ ∂U n)) t := by
  have hh := (hS.time_deriv ht).add ((phase_deriv t).mul (hS.weighted_deriv ht h.integrable))
  rw [moment h.integrable hpos (hS.continuousD ht), flux_test h (hS.space t ht)]
  have he : (fun s => ∫ x, F s x * rho h.integrable s x ∂U n) =ᶠ[𝓝 t]
      (fun s => (∫ x, F s x ∂U n) + phase s * ∫ x, F s x * g x ∂U n) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact moment h.integrable hpos (hS.space s hs).continuous _
  convert hh.congr_of_eventuallyEq he using 1
  ring

theorem rho_integrable (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) (s : ℝ) :
    Integrable (rho h.integrable s) (U n) := by
  by_contra hbad
  exact zero_ne_one ((integral_undef hbad).symm.trans (rho_mass h hpos s))

theorem kinetic_velocity (hg : Integrable g (U n)) (ht : t ∈ Ioc (0 : ℝ) 1)
    (x : Space n) :
    rho hg t x * ‖velocity hg t x‖ ^ 2 = kinetic (rho hg) (flux g) t x := by
  have hs : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  rw [kinetic, ← rho_velocity hg hs x, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases hz : rho hg t x = 0
  · simp [hz]
  field_simp

theorem kinetic_test (hg : Integrable g (U n)) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hS : Subsolution F D) (x : Space n) :
    D t x * rho hg t x + ⟪flux g t x, grad (F t) x⟫_ℝ ≤ kinetic (rho hg) (flux g) t x := by
  have hs : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hh := mul_le_mul_of_nonneg_left (hS.hj t ht.1 x (velocity hg t x)) (rho_nonneg hg hs x)
  rw [kinetic_velocity hg ht, mul_add, ← real_inner_smul_left, rho_velocity hg hs x, mul_comm] at hh
  exact hh

theorem rate_bound (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    (hS : Subsolution F D) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x, D t x * rho h.integrable t x ∂U n) +
      (∫ x, ⟪flux g t x, grad (F t) x⟫_ℝ ∂U n) ≤ power (U n) (rho h.integrable) (flux g) t := by
  have hi := continuous_mul_integrable (hS.continuousD ht.1) (rho_integrable h hpos t)
  have hj := flux_test_integrable g (hS.space t ht.1) t
  rw [← integral_add hi hj]
  exact integral_mono (hi.add hj) (kinetic_integrable h.integrable ⟨ht.1.le, ht.2⟩)
    (kinetic_test h.integrable ht hS)

/-- Continuity of the power away from the endpoints. Domination is uniform
even when the final density vanishes on a set of positive measure. -/
theorem power_continuousAt (hg : Integrable g (U n)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (power (U n) (rho hg) (flux g)) t := by
  have hi : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  refine tendsto_integral_filter_of_dominated_convergence (F := kinetic (rho hg) (flux g))
    (f := kinetic (rho hg) (flux g) t) (fun x => 4 * ‖field g x‖ ^ 2)
    ?_ ?_ ((field_integrable_sq g).const_mul 4) ?_
  · filter_upwards [hi] with s hs
    exact (kinetic_integrable hg hs).aestronglyMeasurable
  · filter_upwards [hi] with s hs
    filter_upwards with x
    have hn : 0 ≤ kinetic (rho hg) (flux g) s x :=
      div_nonneg (sq_nonneg _) (rho_nonneg hg hs x)
    exact (Real.norm_of_nonneg hn).le.trans (kinetic_bound hg hs x)
  · filter_upwards with x
    have hc : Continuous (fun s => flux g s x) := by unfold flux speed; fun_prop
    have hr : Continuous (fun s => rho hg s x) := by unfold rho phase; fun_prop
    exact (((hc.norm.pow 2).continuousAt).div hr.continuousAt
      (rho_pos hg ⟨ht.1.le, ht.2⟩ x).ne').tendsto

/-- Integrate the Hamilton–Jacobi inequality through time one. We use continuity
of the primitive of power at one, so that the vacuum convention at that single
time cannot affect the estimate. -/
theorem integrated_test (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    (hS : Subsolution F D) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x, F 1 x * rho h.integrable 1 x ∂U n) -
      (∫ x, F t x * rho h.integrable t x ∂U n) ≤ action (U n) (rho h.integrable) (flux g) := by
  let p := power (U n) (rho h.integrable) (flux g)
  let W (s : ℝ) := ∫ r in (0 : ℝ)..s, p r
  let m (s : ℝ) := ∫ x, F s x * rho h.integrable s x ∂U n
  let d (s : ℝ) := (∫ x, D s x * rho h.integrable s x ∂U n) +
      (∫ x, ⟪flux g s x, grad (F s) x⟫_ℝ ∂U n)
  have hi : IntegrableOn p (Icc 0 1) := power_integrable h.integrable
  have hw : ContinuousOn W (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  have hw' (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt W (p s) s := by
    have hpi : IntervalIntegrable p volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).mpr
        (hi.mono_set (Icc_subset_Icc le_rfl hs.2.le))
    have hp : Measurable p := measurable_power _ (rho_measurable _) (flux_measurable _)
    exact intervalIntegral.integral_hasDerivAt_right hpi
      hp.aestronglyMeasurable.stronglyMeasurableAtFilter (power_continuousAt _ hs)
  have hm : ContinuousOn m (Ioc 0 1) := fun s hs =>
    (moment_deriv h hpos hS hs.1).continuousAt.continuousWithinAt
  have ha : AntitoneOn (fun s => m s - W s) (Ioc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => d s - p s)
      (convex_Ioc _ _) (hm.sub (hw.mono Ioc_subset_Icc_self))
    · rw [interior_Ioc]
      intro s hs
      exact ((moment_deriv h hpos hS hs.1).sub (hw' s hs)).hasDerivWithinAt
    · intro s hs
      exact sub_nonpos.mpr (rate_bound h hpos hS (interior_subset hs))
  have hh := ha ht (right_mem_Ioc.mpr zero_lt_one) ht.2
  have hn : 0 ≤ W t := by
    apply intervalIntegral.integral_nonneg ht.1.le
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (rho_nonneg h.integrable hs' x)
  have he : action (U n) (rho h.integrable) (flux g) = W 1 := by
    unfold action W p
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [he]
  change m 1 - m t ≤ W 1
  linarith

end Neumann
end CubeLocal
