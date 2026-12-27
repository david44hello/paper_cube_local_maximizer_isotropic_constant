-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Path

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

variable {n : ℕ} {g : Density n} {δ B s : ℝ}

/-- Kinetic density of the explicit path, with the vacuum case at s = 1
included. The factor (1-s)² cancels before integration. -/
theorem kinetic_bound (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1) (x : Space n) :
    kinetic (rho hg) (flux g) s x ≤ 4 * ‖field g x‖ ^ 2 := by
  rcases hs.2.eq_or_lt with h | h
  · subst s
    simp [kinetic, flux, speed]
  have hp := rho_pos hg ⟨hs.1, h⟩ x
  rw [kinetic, div_le_iff₀ hp, flux, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, speed]
  have he := mul_le_mul_of_nonneg_left (rho_lower hg hs x) (sq_nonneg ‖field g x‖)
  nlinarith

theorem field_integrable_sq (g : Density n) :
    Integrable (fun x => ‖field g x‖ ^ 2) (U n) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (field g))).mp
    (Lp.memLp (field g))

theorem kinetic_measurable {r : Curve n} {j : Flux n}
    (hr : Measurable (Function.uncurry r)) (hj : Measurable (Function.uncurry j)) (s : ℝ) :
    Measurable (kinetic r j s) := by
  have hm : Measurable (fun x : Space n => (s,x)) := measurable_const.prodMk measurable_id
  have h₁ : Measurable (r s) := hr.comp hm
  have h₂ : Measurable (j s) := hj.comp hm
  exact (h₂.norm.pow_const 2).div h₁

theorem kinetic_integrable (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (kinetic (rho hg) (flux g) s) (U n) := by
  have hm := kinetic_measurable (rho_measurable hg) (flux_measurable g) s
  refine Integrable.mono' ((field_integrable_sq g).const_mul 4) hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hn : 0 ≤ kinetic (rho hg) (flux g) s x :=
    div_nonneg (sq_nonneg _) (rho_nonneg hg hs x)
  exact (Real.norm_of_nonneg hn).le.trans (kinetic_bound hg hs x)

theorem power_bound (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1) :
    power (U n) (rho hg) (flux g) s ≤ 4 * ∫ x, ‖field g x‖ ^ 2 ∂U n := by
  rw [← integral_const_mul]
  exact integral_mono (kinetic_integrable hg hs) ((field_integrable_sq g).const_mul 4)
    (kinetic_bound hg hs)

theorem power_integrable (hg : Integrable g (U n)) :
    IntegrableOn (power (U n) (rho hg) (flux g)) (Icc 0 1) := by
  have hi : IntegrableOn (fun _ => 4 * ∫ x, ‖field g x‖ ^ 2 ∂U n) (Icc (0 : ℝ) 1) :=
    integrableOn_const
  refine Integrable.mono' hi
    (measurable_power _ (rho_measurable hg) (flux_measurable g)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hn : 0 ≤ power (U n) (rho hg) (flux g) t :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (rho_nonneg hg ht x)
  rw [Real.norm_of_nonneg hn]
  exact power_bound hg ht

theorem action_bound (h : Data g δ B) :
    action (U n) (rho h.integrable) (flux g) ≤
      4 * ∫ t in Ioi 0, ∫ x, g x * P t g x ∂U n := by
  have hi : IntegrableOn (fun _ => 4 * ∫ x, ‖field g x‖ ^ 2 ∂U n) (Icc (0 : ℝ) 1) :=
    integrableOn_const
  refine (setIntegral_mono_on (power_integrable h.integrable) hi measurableSet_Icc
    (fun _ hs => power_bound h.integrable hs)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul, field_energy h]

theorem admissible (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) :
    Admissible (U n) (rho h.integrable) (flux g) where
  density_meas := rho_measurable _
  flux_meas := flux_measurable _
  nonneg := fun _ hs => rho_nonneg _ hs
  vacuum := fun _ hs => vacuum _ hs
  mass := fun s _ => rho_mass h hpos s
  weak_continuous := by
    intro f hf
    simp_rw [moment h.integrable hpos hf]
    unfold phase
    fun_prop
  test_integrable := fun _ hf s _ => flux_test_integrable _ hf s
  test_continuous := by
    intro f hf
    simp_rw [flux_test h hf]
    unfold speed
    fun_prop
  equation := fun _ hf s _ => continuity_equation h hpos hf s
  kinetic_integrable := fun _ hs => kinetic_integrable _ hs
  power_integrable := power_integrable _

theorem initial (hg : Integrable g (U n)) :
    marginal (U n) (rho hg) 0 = law (unif (cube n)) := by
  simp [marginal, rho, phase, U]

theorem terminal {z : Density n} {M : ℝ}
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x)
    (hm : (∫ x, z x) = 1) (hg : Integrable (perturbation z) (U n)) :
    marginal (U n) (rho hg) 1 = law z := by
  have hpos := (perturbation_bounds hz).mono fun _ hx => hx.1
  have he : (fun x => ENNReal.ofReal (rho hg 1 x)) =ᵐ[U n]
      fun x => ENNReal.ofReal (1 + perturbation z x) := by
    filter_upwards [rep_ae hg hpos] with x hx
    norm_num [rho, phase, hx]
  have hi : Integrable z := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm)
  have hu : Measurable (fun x => ENNReal.ofReal (unif (cube n) x)) :=
    (measurable_const.indicator (show MeasurableSet (cube n) from measurableSet_Icc)).ennreal_ofReal
  have hp : AEMeasurable (fun x => ENNReal.ofReal (1 + perturbation z x)) volume := by
    unfold perturbation
    exact (aemeasurable_const.add ((aemeasurable_const.mul hi.aemeasurable).sub
      aemeasurable_const)).ennreal_ofReal
  rw [marginal, withDensity_congr_ae he, U, law, ← withDensity_mul₀ hu.aemeasurable hp]
  apply withDensity_congr_ae
  filter_upwards [perturbation_eq hz] with x hx
  have hn : 0 ≤ unif (cube n) x := indicator_nonneg (fun _ _ => by
    rw [cube_vol]; positivity) _
  change perturbation z x * unif (cube n) x = z x - unif (cube n) x at hx
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hn]
  congr 1
  linarith

end Neumann
end CubeLocal
