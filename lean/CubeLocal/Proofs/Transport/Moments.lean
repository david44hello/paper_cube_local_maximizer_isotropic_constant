-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Transport.Frame

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Transport
variable {n : ℕ} {f g : Density n}

theorem cov_in_law (hf : EvenLaw f) (i j : Fin n) :
    Integrable (fun x => x i * x j) (law f) ∧ (∫ x, x i * x j ∂law f) = cov f i j := by
  have hm := hf.usc.measurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he (x : Space n) : (ENNReal.ofReal (f x)).toReal • (x i * x j) = x i * x j * f x := by
    rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, mul_comm]
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' hm ht,
    integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable ht]
  simp only [he]
  exact ⟨BallMoment.cov_integrable hf i j, rfl⟩

theorem coord_pair {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → Space n}
    (hu : Measurable u) (he : μ.map u = law f) (hf : EvenLaw f) (i j : Fin n) :
    Integrable (fun p => u p i * u p j) μ ∧ (∫ p, u p i * u p j ∂μ) = cov f i j := by
  have hp := cov_in_law hf i j
  rw [← he] at hp
  have hm : StronglyMeasurable (fun x : Space n => x i * x j) :=
    ((continuous_apply i).mul (continuous_apply j)).stronglyMeasurable
  rw [integral_map hu.aemeasurable hm.aestronglyMeasurable] at hp
  exact ⟨hp.1.comp_measurable hu, hp.2⟩

theorem cross_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Space n} (hu : Measurable u) (hv : Measurable v)
    (he : μ.map u = law f) (he' : μ.map v = law g) (hf : EvenLaw f) (hg : EvenLaw g)
    (i j : Fin n) : Integrable (fun p => u p i * v p j) μ := by
  refine ((coord_pair hu he hf i i).1.add (coord_pair hv he' hg j j).1).mono'
    (by fun_prop) ?_
  filter_upwards with p
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u p i - v p j), sq_nonneg (u p i + v p j)]

theorem cost_int {μ : Measure (Space n × Space n)} (h₁ : μ.map Prod.fst = law f)
    (h₂ : μ.map Prod.snd = law g) (hf : EvenLaw f) (hg : EvenLaw g) : Integrable cost μ := by
  unfold cost sqNorm
  refine integrable_finsetSum _ fun i _ => ?_
  have hx := (coord_pair measurable_fst h₁ hf i i).1
  have hy := (coord_pair measurable_snd h₂ hg i i).1
  have hm := cross_int measurable_fst measurable_snd h₁ h₂ hf hg i i
  refine ((hx.add hy).sub (hm.const_mul 2)).congr ?_
  filter_upwards with p
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end Transport
end CubeLocal
