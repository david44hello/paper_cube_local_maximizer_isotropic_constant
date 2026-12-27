-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma continuous_sqNorm {n : ℕ} : Continuous (sqNorm : Space n → ℝ) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun x : Space n => ∑ i ∈ s, (x i) ^ 2) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty]
      exact continuous_const
    · intro a s ha ih
      have heq : (fun x : Space n => ∑ i ∈ insert a s, (x i) ^ 2) =
          fun x : Space n => (x a) ^ 2 + ∑ i ∈ s, (x i) ^ 2 := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      have ha_cont : Continuous fun x : Space n => (x a) ^ 2 :=
        (continuous_apply a : Continuous fun x : Space n => x a).pow 2
      exact ha_cont.add ih
  show Continuous fun x : Space n => ∑ i ∈ Finset.univ, (x i) ^ 2
  exact h Finset.univ

private lemma sqNorm_nonneg {n : ℕ} (x : Space n) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma cost_nonneg {n : ℕ} (z : Space n × Space n) : 0 ≤ cost z :=
  sqNorm_nonneg (z.1 - z.2)

private lemma continuous_cost {n : ℕ} : Continuous (cost : Space n × Space n → ℝ) :=
  continuous_sqNorm.comp (continuous_fst.sub continuous_snd)

private lemma cost_le {n : ℕ} (z : Space n × Space n) :
    cost z ≤ 2 * sqNorm z.1 + 2 * sqNorm z.2 := by
  unfold cost sqNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change (z.1 i - z.2 i) ^ 2 ≤ 2 * (z.1 i) ^ 2 + 2 * (z.2 i) ^ 2
  nlinarith [sq_nonneg (z.1 i + z.2 i)]

lemma law_isProbabilityMeasure {n : ℕ} {f : Density n} (hf : EvenLaw f) :
    IsProbabilityMeasure (law f) := by
  have hf_int : Integrable f volume := by
    by_contra h
    exact one_ne_zero (hf.mass.symm.trans (integral_undef h))
  refine ⟨?_⟩
  rw [law, withDensity_apply]
  · rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all volume hf.nonneg), hf.mass, ENNReal.ofReal_one]
  · exact MeasurableSet.univ

private lemma map_fst_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

private lemma map_snd_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    (μ.prod ν).map Prod.snd = ν := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set α) ×ˢ s := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]

private lemma integrable_coord_sq_law {n : ℕ} {f : Density n} (hf : EvenLaw f) {i : Fin n}
    (hfi : Integrable (fun x => x i * x i * f x) volume) :
    Integrable (fun x => (x i) ^ 2) (law f) := by
  refine ⟨((continuous_apply i).pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all (law f) fun x => sq_nonneg (x i))]
  have hfin : ∫⁻ x, ENNReal.ofReal (x i * x i * f x) < ∞ :=
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all volume fun x => mul_nonneg (mul_self_nonneg (x i)) (hf.nonneg x))).mp
      hfi.hasFiniteIntegral
  have hfm : Measurable fun x => ENNReal.ofReal (f x) :=
    ENNReal.continuous_ofReal.measurable.comp hf.usc.measurable
  have hgm : Measurable fun x : Space n => ENNReal.ofReal ((x i) ^ 2) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_apply i).pow 2).measurable
  rw [law, lintegral_withDensity_eq_lintegral_mul]
  all_goals try first | exact hfm | exact hgm
  refine lt_of_eq_of_lt ?_ hfin
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal (f x) * ENNReal.ofReal ((x i) ^ 2) = ENNReal.ofReal (x i * x i * f x)
  rw [← ENNReal.ofReal_mul (hf.nonneg x)]
  congr 1
  ring

private lemma integrable_sqNorm_law {n : ℕ} {f : Density n} (hf : EvenLaw f)
    (hfi : ∀ i : Fin n, Integrable fun x => x i * x i * f x) :
    Integrable sqNorm (law f) := by
  have h : ∀ s : Finset (Fin n),
      Integrable (fun x : Space n => ∑ i ∈ s, (x i) ^ 2) (law f) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty]
      have h0 : Continuous fun _ : Space n => (0 : ℝ) := continuous_const
      refine ⟨h0.aestronglyMeasurable, ?_⟩
      have hge : (0 : Space n → ℝ) ≤ᵐ[law f] fun _ : Space n => (0 : ℝ) :=
        ae_of_all (law f) fun _ => le_rfl
      refine (hasFiniteIntegral_iff_ofReal hge).mpr ?_
      simp
    · intro a s ha ih
      have heq : (fun x : Space n => ∑ i ∈ insert a s, (x i) ^ 2) =
          fun x : Space n => (x a) ^ 2 + ∑ i ∈ s, (x i) ^ 2 := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (integrable_coord_sq_law hf (hfi a)).add ih
  show Integrable (fun x : Space n => ∑ i ∈ Finset.univ, (x i) ^ 2) (law f)
  exact h Finset.univ

private lemma integrable_sqNorm_comp {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {n : ℕ} {μ : Measure α} {ν : Measure (Space n)}
    {p : α → Space n} (hp : Continuous p) (hmap : μ.map p = ν)
    (hsq : Integrable sqNorm ν) :
    Integrable (fun z => sqNorm (p z)) μ := by
  refine ⟨(continuous_sqNorm.comp hp).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun z => sqNorm_nonneg (p z))]
  have hfin : ∫⁻ x, ENNReal.ofReal (sqNorm x) ∂ν < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all ν sqNorm_nonneg)).mp hsq.hasFiniteIntegral
  rw [← hmap] at hfin
  have hsq_cont : Continuous (sqNorm : Space n → ℝ) := continuous_sqNorm
  have h1 : Measurable fun x : Space n => ENNReal.ofReal (sqNorm x) :=
    ENNReal.continuous_ofReal.measurable.comp hsq_cont.measurable
  have h2 : Measurable p := hp.measurable
  rw [lintegral_map] at hfin
  all_goals try first | exact h1 | exact h2
  exact hfin

theorem finite_coupling {n : ℕ} {f g : Density n} (hf : EvenLaw f) (hg : EvenLaw g)
    (hfi : ∀ i : Fin n, Integrable fun x => x i * x i * f x)
    (hgi : ∀ i : Fin n, Integrable fun x => x i * x i * g x) :
    ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧
      μ.map Prod.snd = law g ∧ Integrable cost μ := by
  haveI : IsProbabilityMeasure (law f) := law_isProbabilityMeasure hf
  haveI : IsProbabilityMeasure (law g) := law_isProbabilityMeasure hg
  refine ⟨(law f).prod (law g), ?_, ?_, ?_⟩
  · exact map_fst_prod_prob (law f) (law g)
  · exact map_snd_prod_prob (law f) (law g)
  · have hfst : ((law f).prod (law g)).map Prod.fst = law f :=
      map_fst_prod_prob (law f) (law g)
    have hsnd : ((law f).prod (law g)).map Prod.snd = law g :=
      map_snd_prod_prob (law f) (law g)
    have h1 : Integrable (fun z : Space n × Space n => sqNorm z.1) ((law f).prod (law g)) :=
      integrable_sqNorm_comp continuous_fst hfst (integrable_sqNorm_law hf hfi)
    have h2 : Integrable (fun z : Space n × Space n => sqNorm z.2) ((law f).prod (law g)) :=
      integrable_sqNorm_comp continuous_snd hsnd (integrable_sqNorm_law hg hgi)
    have hbound : Integrable (fun z : Space n × Space n => 2 * sqNorm z.1 + 2 * sqNorm z.2)
        ((law f).prod (law g)) :=
      (h1.const_mul 2).add (h2.const_mul 2)
    refine hbound.mono' continuous_cost.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (cost_nonneg z)]
    exact cost_le z

end CubeLocal
