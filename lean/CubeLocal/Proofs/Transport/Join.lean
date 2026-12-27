-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Transport.Moments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Transport
open Matrix
variable {n : ℕ} {f g : Density n}

open ProbabilityTheory

variable {h : Density n}

abbrev Triple (n : ℕ) := (Space n × Space n) × Space n

def lastPair (p : Triple n) := (p.1.2, p.2)
def ends (p : Triple n) := (p.1.1, p.2)

theorem lastPair_meas : Measurable (lastPair (n := n)) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

theorem ends_meas : Measurable (ends (n := n)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

/-- Join two couplings with the same middle marginal by conditioning the
second pair on its first coordinate. -/
theorem glue (μ ν : Measure (Space n × Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : μ.map Prod.snd = ν.map Prod.fst) :
    ∃ γ : Measure (Triple n), γ.map Prod.fst = μ ∧ γ.map lastPair = ν := by
  let κ := ν.condKernel
  let γ : Measure (Triple n) := μ ⊗ₘ (κ.comap Prod.snd measurable_snd)
  refine ⟨γ, Measure.fst_compProd _ _, ?_⟩
  ext s hs
  have hd : ν.fst ⊗ₘ κ = ν := ν.disintegrate ν.condKernel
  have hm : Measurable (fun x => κ x (Prod.mk x ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  calc
    γ.map lastPair s = ∫⁻ p : Space n × Space n, κ p.2 (Prod.mk p.2 ⁻¹' s) ∂μ := by
      rw [Measure.map_apply lastPair_meas hs, show γ =
        μ ⊗ₘ (κ.comap Prod.snd measurable_snd) from rfl,
        Measure.compProd_apply (lastPair_meas hs)]
      simp only [Kernel.comap_apply, lastPair, preimage_preimage, Function.comp_def]
    _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' s) ∂ν.fst := by
      change _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' s) ∂(ν.map Prod.fst)
      rw [← he, lintegral_map hm measurable_snd]
    _ = ν s := by rw [← Measure.compProd_apply hs, hd]

theorem ends_cost (p : Triple n) : cost (ends p) ≤ 2 * (cost p.1 + cost (lastPair p)) := by
  unfold cost sqNorm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [ends, lastPair, Pi.sub_apply]
  nlinarith [sq_nonneg (p.1.1 i + p.2 i - 2 * p.1.2 i)]

private theorem cost_meas : Measurable (cost (n := n)) := by
  unfold cost sqNorm
  fun_prop

theorem joined_le (hf : EvenLaw f) (hh : EvenLaw h) {a b : ℝ}
    (ha : a ∈ costs f g) (hb : b ∈ costs g h) : w2sq f h ≤ 2 * (a + b) := by
  obtain ⟨μ, h₁, h₂, hi, rfl⟩ := ha
  obtain ⟨ν, h₃, h₄, hj, rfl⟩ := hb
  letI := law_isProbabilityMeasure hf
  letI := law_isProbabilityMeasure hh
  haveI : IsFiniteMeasure (μ.map Prod.fst) := h₁ ▸ inferInstanceAs (IsFiniteMeasure (law f))
  haveI : IsFiniteMeasure (ν.map Prod.snd) := h₄ ▸ inferInstanceAs (IsFiniteMeasure (law h))
  haveI : IsFiniteMeasure μ := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_of_map measurable_snd.aemeasurable
  obtain ⟨γ, hx, hy⟩ := glue μ ν (h₂.trans h₃.symm)
  have hl : (γ.map ends).map Prod.fst = law f := by
    rw [Measure.map_map measurable_fst ends_meas]
    change γ.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hx, h₁]
  have hr : (γ.map ends).map Prod.snd = law h := by
    rw [Measure.map_map measurable_snd ends_meas]
    change γ.map (Prod.snd ∘ lastPair) = _
    rw [← Measure.map_map measurable_snd lastPair_meas, hy, h₄]
  have hcost := cost_int hl hr hf hh
  have hl' : Integrable (fun p : Triple n => cost p.1) γ :=
    (show Integrable cost (γ.map Prod.fst) by rwa [hx]).comp_measurable measurable_fst
  have hr' : Integrable (fun p : Triple n => cost (lastPair p)) γ :=
    (show Integrable cost (γ.map lastPair) by rwa [hy]).comp_measurable lastPair_meas
  refine le_trans (w2sq_le ⟨γ.map ends, hl, hr, hcost, rfl⟩) ?_
  rw [integral_map ends_meas.aemeasurable cost_meas.aestronglyMeasurable,
    ← hx, ← hy, integral_map measurable_fst.aemeasurable cost_meas.aestronglyMeasurable,
    integral_map lastPair_meas.aemeasurable cost_meas.aestronglyMeasurable,
    ← integral_add hl' hr', ← integral_const_mul]
  exact integral_mono (hcost.comp_measurable ends_meas) ((hl'.add hr').const_mul 2) ends_cost

theorem triangle (hf : EvenLaw f) (hh : EvenLaw h) (h₁ : (costs f g).Nonempty)
    (h₂ : (costs g h).Nonempty) : w2sq f h ≤ 2 * (w2sq f g + w2sq g h) := by
  have hi : w2sq f h / 2 - w2sq g h ≤ w2sq f g := by
    refine le_csInf h₁ (fun a ha => ?_)
    have hj : w2sq f h / 2 - a ≤ w2sq g h := by
      refine le_csInf h₂ (fun b hb => ?_)
      linarith [joined_le hf hh ha hb]
    linarith
  linarith

end Transport
end CubeLocal
