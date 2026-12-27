-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Density

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

/-- The diagonal is an admissible zero-cost coupling for any density. -/
theorem self_cost_witness (f : Density n) :
    ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧ μ.map Prod.snd = law f ∧
      Integrable cost μ ∧ (∫ p, cost p ∂μ) = 0 := by
  let d := fun x : Space n => (x, x)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  have h₁ : ((law f).map d).map Prod.fst = law f := by
    rw [Measure.map_map measurable_fst hd]
    exact Measure.map_id
  have h₂ : ((law f).map d).map Prod.snd = law f := by
    rw [Measure.map_map measurable_snd hd]
    exact Measure.map_id
  have he : cost ∘ d = (fun _ => 0) := by
    ext x
    simp [cost, sqNorm, d]
  have hi : Integrable cost ((law f).map d) := by
    rw [integrable_map_measure (cost_meas n).aestronglyMeasurable hd.aemeasurable, he]
    exact integrable_zero _ _ _
  refine ⟨(law f).map d, h₁, h₂, hi, ?_⟩
  rw [integral_map hd.aemeasurable (cost_meas n).aestronglyMeasurable]
  change (∫ x, (cost ∘ d) x ∂law f) = 0
  rw [he, integral_zero]

theorem self_cost (f : Density n) : w2sq f f ≤ 0 := by
  obtain ⟨μ, h₁, h₂, hi, he⟩ := self_cost_witness f
  exact (w2_le h₁ h₂ hi).trans_eq he

theorem exists_density_witness (hn : 2 ≤ n) (hf : EvenLaw f) (he : tv f (unif (cube n)) = δ)
    (hs : δ < 1 / (64 * (n : ℝ)^2)) :
    ∃ z : Density n, Measurable z ∧ (∫ x, z x) = 1 ∧
    (∀ᵐ x, 0 ≤ z x ∧ z x ≤ Heat.returnedFactor n * unif (cube n) x) ∧
    tv z (unif (cube n)) ≤ δ ∧
    ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧ μ.map Prod.snd = law z ∧
      Integrable cost μ ∧ (∫ p, cost p ∂μ) ≤ 23 * δ^2 := by
  have hδ : 0 ≤ δ := he ▸ tv_nonneg f (unif (cube n))
  rcases hδ.eq_or_lt with h | h
  · have heq := (tv_zero_iff hf.mass (unif_mass n)).mp (he.trans h.symm)
    obtain ⟨μ, h₁, h₂, hi, hc⟩ := self_cost_witness f
    refine ⟨f, hf.usc.measurable, hf.mass, ?_, he.le, μ, h₁, h₂, hi,
      hc.le.trans (by positivity)⟩
    filter_upwards [heq] with x hx
    rw [hx]
    refine ⟨unif_nonneg n x, le_mul_of_one_le_left (unif_nonneg n x) ?_⟩
    unfold Heat.returnedFactor
    exact le_add_of_nonneg_left (by positivity)
  · have D : Data f δ := ⟨hn, hf, h, he, hs⟩
    exact ⟨density f, density_meas f, D.density_mass, D.density_upper, D.density_tv,
      D.cost_witness D.law_density⟩

theorem exists_density (hn : 2 ≤ n) (hf : EvenLaw f) (he : tv f (unif (cube n)) = δ)
    (hs : δ < 1 / (64 * (n : ℝ)^2)) :
    ∃ z : Density n, Measurable z ∧ (∫ x, z x) = 1 ∧
    (∀ᵐ x, 0 ≤ z x ∧ z x ≤ Heat.returnedFactor n * unif (cube n) x) ∧
    tv z (unif (cube n)) ≤ δ ∧ w2sq f z ≤ 23 * δ^2 := by
  obtain ⟨z, hm, hi, hb, ht, μ, h₁, h₂, hc, hw⟩ := exists_density_witness hn hf he hs
  exact ⟨z, hm, hi, hb, ht, (w2_le h₁ h₂ hc).trans hw⟩

end Return

/-- Coupling for gluing, with the numerical cost constant exposed. -/
theorem returned_law_witness_23 (n : ℕ) (hn : 2 ≤ n) (f : Density n) (hf : EvenLaw f) :
    let δ := tv f (unif (cube n))
    δ < 1 / (64 * (n : ℝ)^2) → ∃ z : Density n, Measurable z ∧ (∫ x, z x) = 1 ∧
      (∀ᵐ x, 0 ≤ z x ∧ z x ≤ Heat.returnedFactor n * unif (cube n) x) ∧
      tv z (unif (cube n)) ≤ 2 * δ ∧
      ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧ μ.map Prod.snd = law z ∧
        Integrable cost μ ∧ (∫ p, cost p ∂μ) ≤ 23 * δ^2 := by
  intro δ hs
  obtain ⟨z, hm, hi, hb, ht, hw⟩ := Return.exists_density_witness hn hf rfl hs
  have hδ : 0 ≤ δ := tv_nonneg f _
  exact ⟨z, hm, hi, hb, ht.trans (by linarith), hw⟩

/-- §9.1 with the transport plan retained for composition. -/
theorem returned_law_witness : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f →
    let δ := tv f (unif (cube n))
    δ < 1 / (64 * (n : ℝ)^2) → ∃ z : Density n, Measurable z ∧ (∫ x, z x) = 1 ∧
      (∀ᵐ x, 0 ≤ z x ∧ z x ≤ Heat.returnedFactor n * unif (cube n) x) ∧
      tv z (unif (cube n)) ≤ 2 * δ ∧
      ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧ μ.map Prod.snd = law z ∧
        Integrable cost μ ∧ (∫ p, cost p ∂μ) ≤ C * δ^2 :=
  ⟨23, by norm_num, returned_law_witness_23⟩

/-- §9.1. Return the exterior mass to the cube with the exact domination
required by Heat, using the universal squared-cost constant 23. -/
theorem returned_law : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f →
    let δ := tv f (unif (cube n))
    δ < 1 / (64 * (n : ℝ)^2) → ∃ z : Density n, Measurable z ∧ (∫ x, z x) = 1 ∧
      (∀ᵐ x, 0 ≤ z x ∧ z x ≤ Heat.returnedFactor n * unif (cube n) x) ∧
      tv z (unif (cube n)) ≤ 2 * δ ∧ w2sq f z ≤ C * δ^2 := by
  obtain ⟨C, hC, h⟩ := returned_law_witness
  refine ⟨C, hC, ?_⟩
  intro n hn f hf δ hs
  obtain ⟨z, hm, hi, hb, ht, μ, h₁, h₂, hc, hw⟩ := h n hn f hf hs
  exact ⟨z, hm, hi, hb, ht, (Return.w2_le h₁ h₂ hc).trans hw⟩

end CubeLocal
