-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Separation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann


/-- The easy-to-test side of quadratic Kantorovich duality on the cube.
Only globally continuous scalar tests are needed. -/
def DualBound {n : ℕ} (μ ν : Measure (Space n)) (A : ℝ) : Prop :=
  ∀ f g : Density n, Continuous f → Continuous g →
    (∀ x ∈ cube n, ∀ y ∈ cube n, f x + g y ≤ cost (x, y)) →
      (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ A

variable {n : ℕ} {μ ν : Measure (Space n)} {A : ℝ}

abbrev Box (n : ℕ) := ↥(cube n)
abbrev Pairs (n : ℕ) := Box n × Box n

local instance (n : ℕ) : CompactSpace (Box n) := isCompact_iff_compactSpace.mp isCompact_Icc

local instance (n : ℕ) : Nonempty (Box n) :=
  ⟨⟨0, (fun _ => by change (-1 : ℝ) ≤ 0; norm_num), fun _ => by exact zero_le_one⟩⟩

def embed (p : Pairs n) : Space n × Space n := (p.1.val, p.2.val)

theorem continuous_embed (n : ℕ) : Continuous (embed (n := n)) := by unfold embed; fun_prop

theorem continuous_cost (n : ℕ) : Continuous (cost (n := n)) := by
  unfold cost sqNorm
  fun_prop

section
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cube_integrable (hμ : ∀ᵐ x ∂μ, x ∈ cube n) {f : Density n} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := (show IsCompact (cube n) from isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hμ.mono fun x hx => hC x hx)

private def offers (μ ν : Measure (Space n)) (A : ℝ) : Set C(Pairs n, ℝ) :=
  {u | ∃ (f g : Density n) (t : ℝ), Continuous f ∧ Continuous g ∧
    (∫ x, f x ∂μ) = 0 ∧ (∫ y, g y ∂ν) = 0 ∧ 0 ≤ t ∧
    ∀ p, f p.1.val + g p.2.val + t * (A - cost (embed p)) ≤ u p}

private theorem mix_mean (hμ : ∀ᵐ x ∂μ, x ∈ cube n) {f g : Density n}
    (hf : Continuous f) (hg : Continuous g) (hf₀ : (∫ x, f x ∂μ) = 0)
    (hg₀ : (∫ x, g x ∂μ) = 0) (a b : ℝ) :
    (∫ x, a * f x + b * g x ∂μ) = 0 := by
  rw [integral_add ((cube_integrable hμ hf).const_mul _) ((cube_integrable hμ hg).const_mul _),
    integral_const_mul, integral_const_mul, hf₀, hg₀]
  ring

private theorem convex_offers (hμ : ∀ᵐ x ∂μ, x ∈ cube n) (hν : ∀ᵐ x ∂ν, x ∈ cube n) :
    Convex ℝ (offers μ ν A) := by
  rintro u ⟨f,g,t,hf,hg,hf₀,hg₀,ht,hu⟩ v ⟨k,l,s,hk,hl,hk₀,hl₀,hs,hv⟩ a b ha hb _
  refine ⟨fun x => a * f x + b * k x, fun y => a * g y + b * l y, a*t + b*s,
    (continuous_const.mul hf).add (continuous_const.mul hk),
    (continuous_const.mul hg).add (continuous_const.mul hl),
    mix_mean hμ hf hk hf₀ hk₀ a b, mix_mean hν hg hl hg₀ hl₀ a b,
    by positivity, fun p => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hu p) ha, mul_le_mul_of_nonneg_left (hv p) hb]

private theorem offers_nonneg (μ ν : Measure (Space n)) (A : ℝ) (u : C(Pairs n, ℝ))
    (hu : 0 ≤ u) : u ∈ offers μ ν A :=
  ⟨fun _ => 0, fun _ => 0, 0, continuous_const, continuous_const, integral_zero _ _,
    integral_zero _ _, le_rfl, fun p => by simpa using (show 0 ≤ u p from hu p)⟩

private theorem offers_no_negative (hμ : ∀ᵐ x ∂μ, x ∈ cube n) (hν : ∀ᵐ x ∂ν, x ∈ cube n)
    (hd : DualBound μ ν A) (r : ℝ) (hr : r < 0) :
    r • (1 : C(Pairs n, ℝ)) ∉ offers μ ν A := by
  rintro ⟨f,g,t,hf,hg,hf₀,hg₀,ht,h⟩
  have hfI := cube_integrable hμ hf
  have hgI := cube_integrable hν hg
  have hle (x : Space n) (hx : x ∈ cube n) (y : Space n) (hy : y ∈ cube n) :
      f x + g y + t * (A - cost (x,y)) ≤ r := by
    simpa only [embed, smul_apply, one_apply, smul_eq_mul, mul_one] using h (⟨x,hx⟩,⟨y,hy⟩)
  rcases ht.eq_or_lt with hz | ht'
  · subst t
    have h₁ : f ≤ᵐ[μ] fun _ => r := by
      filter_upwards [hμ] with x hx
      have h₂ : g ≤ᵐ[ν] fun _ => r - f x := by
        filter_upwards [hν] with y hy
        linarith [hle x hx y hy]
      have hh := integral_mono_ae hgI (integrable_const _) h₂
      simp [hg₀] at hh
      linarith
    have hh := integral_mono_ae hfI (integrable_const _) h₁
    simp [hf₀] at hh
    linarith
  have hh := hd (fun x => f x / t + (A - r / t)) (fun y => g y / t)
    ((hf.div_const _).add continuous_const) (hg.div_const _) (by
      intro x hx y hy
      field_simp
      linarith [hle x hx y hy])
  rw [integral_add (hfI.div_const _) (integrable_const _), integral_div, integral_div] at hh
  simp [hf₀, hg₀] at hh
  linarith [div_neg_of_neg_of_pos hr ht']

private theorem compact_integrable {σ : Measure (Pairs n)} [IsProbabilityMeasure σ]
    {u : Pairs n → ℝ} (hu : Continuous u) : Integrable u σ :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem joint_test (hμ : ∀ᵐ x ∂μ, x ∈ cube n) (hν : ∀ᵐ x ∂ν, x ∈ cube n)
    {σ : Measure (Pairs n)} [IsProbabilityMeasure σ]
    (hs : ∀ u ∈ offers μ ν A, 0 ≤ ∫ p, u p ∂σ)
    {f g : Density n} (hf : Continuous f) (hg : Continuous g) :
    (∫ p, f p.1.val + g p.2.val ∂σ) = (∫ x, f x ∂μ) + ∫ y, g y ∂ν := by
  have hlo (f g : Density n) (hf : Continuous f) (hg : Continuous g) :
      (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ ∫ p, f p.1.val + g p.2.val ∂σ := by
    let a := ∫ x, f x ∂μ
    let b := ∫ y, g y ∂ν
    have hc : Continuous (fun p : Pairs n => f p.1.val + g p.2.val) :=
      (hf.comp (continuous_subtypeVal.comp continuous_fst)).add
        (hg.comp (continuous_subtypeVal.comp continuous_snd))
    let u : C(Pairs n, ℝ) :=
      ⟨fun p => (f p.1.val + g p.2.val) - (a + b), hc.sub continuous_const⟩
    have hu : u ∈ offers μ ν A := by
      refine ⟨fun x => f x - a, fun y => g y - b, 0, hf.sub continuous_const,
        hg.sub continuous_const, ?_, ?_, le_rfl, fun p => ?_⟩
      · rw [integral_sub (cube_integrable hμ hf) (integrable_const _)]
        simp [a]
      · rw [integral_sub (cube_integrable hν hg) (integrable_const _)]
        simp [b]
      · change f _ - a + (g _ - b) + 0 * _ ≤ f _ + g _ - (a + b)
        linarith
    have he := hs u hu
    change 0 ≤ ∫ p, (f p.1.val + g p.2.val) - (a + b) ∂σ at he
    rw [integral_sub (compact_integrable hc) (integrable_const _)] at he
    simpa [a, b] using sub_nonneg.mp he
  refine le_antisymm ?_ (hlo f g hf hg)
  simpa only [Pi.neg_apply, ← neg_add, integral_neg, neg_le_neg_iff] using hlo (-f) (-g) hf.neg hg.neg

/-- A plan with cost at most A, constructed directly from continuous dual tests. -/
theorem coupling_of_dual (hμ : ∀ᵐ x ∂μ, x ∈ cube n) (hν : ∀ᵐ x ∂ν, x ∈ cube n)
    (hd : DualBound μ ν A) :
    ∃ γ : Measure (Space n × Space n), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      Integrable cost γ ∧ (∫ p, cost p ∂γ) ≤ A := by
  obtain ⟨σ, hσ, hs⟩ := positive_separation (convex_offers hμ hν)
    (offers_nonneg μ ν A) (offers_no_negative hμ hν hd)
  have he := (continuous_embed n).measurable
  have hc := continuous_cost n
  have hi := hc.comp (continuous_embed n)
  refine ⟨σ.map embed, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst he]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (measurable_fst.comp he).aemeasurable f.continuous.aestronglyMeasurable]
    simpa [embed] using joint_test hμ hν hs f.continuous (continuous_const (y := (0 : ℝ)))
  · rw [Measure.map_map measurable_snd he]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map (measurable_snd.comp he).aemeasurable g.continuous.aestronglyMeasurable]
    simpa [embed] using joint_test hμ hν hs (continuous_const (y := (0 : ℝ))) g.continuous
  · exact (integrable_map_measure hc.aestronglyMeasurable he.aemeasurable).mpr
      (compact_integrable hi)
  · rw [integral_map he.aemeasurable hc.aestronglyMeasurable]
    let u : C(Pairs n, ℝ) := ⟨fun p => A - cost (embed p), continuous_const.sub hi⟩
    have hu : u ∈ offers μ ν A := by
      refine ⟨fun _ => 0, fun _ => 0, 1, continuous_const, continuous_const,
        integral_zero _ _, integral_zero _ _, zero_le_one, fun p => ?_⟩
      simp [u]
    have h := hs u hu
    change 0 ≤ ∫ p, A - cost (embed p) ∂σ at h
    have hci : Integrable (fun p => cost (embed p)) σ := compact_integrable hi
    rw [integral_sub (integrable_const _) hci] at h
    simpa using sub_nonneg.mp h

end
end Neumann
end CubeLocal
