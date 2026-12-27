-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Test

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

variable {n : ℕ} {g : Density n} {δ B t : ℝ}

theorem integral_marginal (hg : Integrable g (U n)) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : Density n) :
    (∫ x, f x ∂marginal (U n) (rho hg) t) = ∫ x, f x * rho hg t x ∂U n := by
  have hm : Measurable (rho hg t) :=
    (rho_measurable hg).comp (show Measurable (fun x : Space n => (t,x)) by fun_prop)
  rw [marginal, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rho_nonneg hg ht x), smul_eq_mul, mul_comm]

theorem probability_marginal (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    (ht : t ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (marginal (U n) (rho h.integrable) t) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [rho_mass h hpos t] using integral_marginal h.integrable ht (fun _ => 1)

theorem supported_marginal (hg : Integrable g (U n)) (t : ℝ) :
    ∀ᵐ x ∂marginal (U n) (rho hg) t, x ∈ cube n :=
  (ae_cube n).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Bounds for pairs of dual tests on a positive-time subinterval. The lower
endpoint approximation can be chosen after fixing the two tests and the time. -/
theorem dual_at_positive_time (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    {a b : Density n} (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ x ∈ cube n, ∀ y ∈ cube n, a x + b y ≤ cost (x,y))
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x, a x * rho h.integrable 1 x ∂U n) +
      (∫ x, b x * rho h.integrable t x ∂U n) ≤ action (U n) (rho h.integrable) (flux g) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let μ := marginal (U n) (rho h.integrable) 1
  let ν := marginal (U n) (rho h.integrable) t
  have hm : IsProbabilityMeasure μ := probability_marginal h hpos h₁
  have hn : IsProbabilityMeasure ν := probability_marginal h hpos ht'
  have hμ : ∀ᵐ x ∂μ, x ∈ cube n := supported_marginal _ _
  have hν : ∀ᵐ x ∂ν, x ∈ cube n := supported_marginal _ _
  rw [← integral_marginal h.integrable h₁, ← integral_marginal h.integrable ht']
  change (∫ x, a x ∂μ) + (∫ x, b x ∂ν) ≤ action (U n) (rho h.integrable) (flux g)
  by_contra! hlt
  let ε := ((∫ x, a x ∂μ) + (∫ x, b x ∂ν) - action (U n) (rho h.integrable) (flux g)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
  obtain ⟨F,D,hS,hF,hG⟩ := envelope hb hab t hε
  have hstep := integrated_test h hpos hS ht
  rw [← integral_marginal h.integrable h₁, ← integral_marginal h.integrable ht'] at hstep
  change (∫ x, F 1 x ∂μ) - (∫ x, F t x ∂ν) ≤ action (U n) (rho h.integrable) (flux g) at hstep
  have hlow : (∫ x, a x - ε ∂μ) ≤ ∫ x, F 1 x ∂μ :=
    integral_mono_ae ((cube_integrable hμ ha).sub (integrable_const _))
      (cube_integrable hμ (hS.space _ zero_lt_one).continuous) (hμ.mono hF)
  have hhigh : (∫ x, F t x ∂ν) ≤ ∫ x, ε - b x ∂ν :=
    integral_mono_ae (cube_integrable hν (hS.space _ ht.1).continuous)
      ((integrable_const _).sub (cube_integrable hν hb)) (hν.mono hG)
  rw [integral_sub (cube_integrable hμ ha) (integrable_const _)] at hlow
  rw [integral_sub (integrable_const _) (cube_integrable hν hb)] at hhigh
  simp only [integral_const, probReal_univ, one_smul] at hlow hhigh
  unfold ε at hlow hhigh
  linarith

/-- Taking the positive starting time to zero only requires continuity of
the moment of the fixed test b. The approximating space-time tests can vary. -/
theorem path_dual (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) :
    DualBound (marginal (U n) (rho h.integrable) 1)
      (marginal (U n) (rho h.integrable) 0) (action (U n) (rho h.integrable) (flux g)) := by
  intro a b ha hb hab
  rw [integral_marginal h.integrable (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩),
      integral_marginal h.integrable (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
  have hc : Continuous (fun t => ∫ x, b x * rho h.integrable t x ∂U n) := by
    simp_rw [moment h.integrable hpos hb]
    unfold phase
    fun_prop
  have ht := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  refine le_of_tendsto (tendsto_const_nhds.add ht) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with t ht₁ ht₂
  exact dual_at_positive_time h hpos ha hb hab ⟨ht₁, le_of_lt ht₂⟩

/-- The actual coupling between the final and initial marginals. Its cost is
bounded by the action of this path, with no transport principle assumed. -/
theorem path_coupling (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) :
    ∃ γ : Measure (Space n × Space n),
      γ.map Prod.fst = marginal (U n) (rho h.integrable) 1 ∧
      γ.map Prod.snd = marginal (U n) (rho h.integrable) 0 ∧
      Integrable cost γ ∧ (∫ p, cost p ∂γ) ≤ action (U n) (rho h.integrable) (flux g) := by
  have hp₁ := probability_marginal h hpos (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hp₀ := probability_marginal h hpos (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  exact coupling_of_dual (supported_marginal h.integrable 1) (supported_marginal h.integrable 0)
    (path_dual h hpos)

end Neumann
end CubeLocal
