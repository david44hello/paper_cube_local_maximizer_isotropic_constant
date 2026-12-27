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

def liftPair (A O : Frame n) (p : Space n × Space n) :=
  (A p.1, Real.sqrt 3 • O p.2)

theorem lift_measurable (A O : Frame n) : Measurable (liftPair A O) :=
  ((frame_measurable A).comp measurable_fst).prodMk
    ((frame_measurable (O.trans (stdFrame n))).comp measurable_snd)

theorem lift_fst (hf : EvenLaw f) (A O : Frame n) (μ : Measure (Space n × Space n))
    (h : μ.map Prod.fst = law (reframe A.symm f)) :
    (μ.map (liftPair A O)).map Prod.fst = law f := by
  rw [Measure.map_map measurable_fst (lift_measurable A O)]
  change μ.map (A ∘ Prod.fst) = _
  rw [← Measure.map_map (frame_measurable A) measurable_fst, h, law_back hf]

theorem lift_snd (A O : Frame n) (μ : Measure (Space n × Space n))
    (h : μ.map Prod.snd = law (unif (cube n))) :
    (μ.map (liftPair A O)).map Prod.snd = law (unif (reference O)) := by
  rw [Measure.map_map measurable_snd (lift_measurable A O)]
  have hs : Measurable (fun y => Real.sqrt 3 • O y) := frame_measurable (O.trans (stdFrame n))
  change μ.map ((fun y => Real.sqrt 3 • O y) ∘ Prod.snd) = _
  rw [← Measure.map_map hs measurable_snd, h, reference_map]

theorem lift_cost (A O : Frame n) (ho : ortho O) (S : Mat n)
    (he : ∀ x : Space n, O ((A.symm.trans (stdFrame n)) x) = S.mulVec x)
    (p : Space n × Space n) :
    sqNorm (S.mulVec (liftPair A O p).1 - (liftPair A O p).2) = 3 * cost p := by
  have he' : S.mulVec (A p.1) = Real.sqrt 3 • O p.1 := by
    rw [← he, LinearEquiv.trans_apply, A.symm_apply_apply, stdFrame_apply, map_smul]
  change sqNorm (S.mulVec (A p.1) - Real.sqrt 3 • O p.2) = _
  rw [he', ← smul_sub, ← map_sub]
  unfold cost
  rw [← ho (p.1 - p.2)]
  unfold sqNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num)]

theorem transport_le (hf : EvenLaw f) {O : Frame n} (ho : ortho O) :
    transportSq f ≤ w2sq f (unif (reference O)) := by
  let F := fun u : {A : Frame n // ortho A} => w2sq f (unif (reference u.val))
  have hb : BddBelow (range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact sq_nonnegative hf (reference_body u.val).evenLaw
  exact ciInf_le (f := F) hb ⟨O, ho⟩

def PolarFactorization (n : ℕ) : Prop :=
  ∀ B : Frame n, ∃ O : Frame n, ortho O ∧ ∃ S : Mat n, S.PosSemidef ∧
    (∀ x : Space n, O (B x) = S.mulVec x) ∧
    (∀ x y : Space n, (O x) ⬝ᵥ (O y) = x ⬝ᵥ y)

def CostEstimate (n : ℕ) : Prop :=
  ∀ S : Mat n, S.PosSemidef → ∀ μ : Measure (Space n × Space n),
    (∀ i j : Fin n, Integrable (fun p => p.1 i * p.1 j) μ ∧
      (∫ p, p.1 i * p.1 j ∂μ) = (1 : Mat n) i j) →
    (∀ i j : Fin n, Integrable (fun p => p.2 i * p.2 j) μ ∧
      (∫ p, p.2 i * p.2 j ∂μ) = (1 : Mat n) i j) →
    (∀ i j : Fin n, Integrable (fun p => p.1 i * p.2 j) μ) →
    (∫ p, sqNorm (p.1 - p.2) ∂μ) ≤ 4 * ∫ p, sqNorm (S.mulVec p.1 - p.2) ∂μ

theorem polar_compare (hp : PolarFactorization n) (hc : CostEstimate n)
    (hf : EvenLaw f) (hi : cov f = 1) (A : Frame n) :
    transportSq f ≤ 12 * w2sq (reframe A.symm f) (unif (cube n)) := by
  obtain ⟨O, ho, S, hs, he, ho'⟩ := hp (A.symm.trans (stdFrame n))
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 12)]
  apply le_csInf (costs_nonempty (reframe_law A.symm hf) (cube_body n).evenLaw)
  rintro _ ⟨μ, h₁, h₂, _, rfl⟩
  let ν := μ.map (liftPair A O)
  have hx : ν.map Prod.fst = law f := lift_fst hf A O μ h₁
  have hy : ν.map Prod.snd = law (unif (reference O)) := lift_snd A O μ h₂
  have hu := (reference_body O).evenLaw
  have hw := hc S hs ν (fun i j => by
      simpa only [hi] using coord_pair measurable_fst hx hf i j)
    (fun i j => by
      simpa only [reference_cov O ho'] using coord_pair measurable_snd hy hu i j)
    (cross_int measurable_fst measurable_snd hx hy hf hu)
  have hcost : (∫ p, cost p ∂ν) ≤ 4 * (3 * ∫ p, cost p ∂μ) := by
    have hm : Continuous (fun p : Space n × Space n => sqNorm (S.mulVec p.1 - p.2)) := by
      have hS := (continuous_const (y := S)).matrix_mulVec
        (continuous_fst : Continuous (Prod.fst : Space n × Space n → Space n))
      unfold sqNorm
      fun_prop
    unfold ν at hw
    rw [integral_map (lift_measurable A O).aemeasurable hm.aestronglyMeasurable] at hw
    simp_rw [lift_cost A O ho S he, integral_const_mul] at hw
    exact hw
  have ht : transportSq f ≤ ∫ p, cost p ∂ν :=
    (transport_le hf ho).trans (w2sq_le ⟨ν, hx, hy, cost_int hx hy hf hu, rfl⟩)
  linarith

end Transport
end CubeLocal
