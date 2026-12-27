-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Radii

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {x y z : Space n} {r t : ℝ}

def fiber (f : Density n) (y : Space n) : Set ℝ :=
  insert 0 (Icc (0:ℝ) 1 ∩ {t | pair y (t • e n) ∈ L (Y f)})
def a (f : Density n) (y : Space n) : ℝ := sSup (fiber f y)
def back (f : Density n) (y : Space n) := (a f y)⁻¹ • y

theorem fiber_compact (hn : 0 < n) (hf : EvenLaw f) (y : Space n) : IsCompact (fiber f y) := by
  have hc : Continuous (fun t : ℝ => pair y (t • e n)) :=
    continuous_pair.comp (by fun_prop : Continuous (fun t : ℝ => (y,t • e n)))
  exact (isCompact_Icc.inter_right ((body (by omega) (Y_law hf)).compact.isClosed.preimage hc)).insert 0

theorem a_nonneg (hn : 0 < n) (hf : EvenLaw f) (y : Space n) : 0 ≤ a f y :=
  le_csSup (fiber_compact hn hf y).bddAbove (mem_insert _ _)

theorem a_mem (hn : 0 < n) (hf : EvenLaw f) (y : Space n) : a f y ∈ fiber f y :=
  (fiber_compact hn hf y).sSup_mem ⟨0,mem_insert _ _⟩

theorem a_le (hn : 0 < n) (hf : EvenLaw f) (y : Space n) : a f y ≤ 1 := by
  rcases a_mem hn hf y with hz|hz
  · exact hz.le.trans zero_le_one
  · exact hz.1.2

theorem a_top (hn : 0 < n) (hf : EvenLaw f) (ha : 0 < a f y) :
    pair y (a f y • e n) ∈ L (Y f) :=
  ((mem_insert_iff.mp (a_mem hn hf y)).resolve_left ha.ne').2

theorem pair_mix (x y z v : Space n) (s t : ℝ) :
    pair (s • x + t • y) (s • z + t • v) = s • pair x z + t • pair y v := by
  rw [pair_add,pair_smul,pair_smul]

theorem shrink_vertical (hf : EvenLaw f) (h : pair y z ∈ L (Y f)) (ht : t ∈ Icc (0:ℝ) 1) :
    pair y (t • z) ∈ L (Y f) := by
  have h' : pair y (-z) ∈ L (Y f) :=
    (mem_L_of_norm f (x := pair y z) (by simp) (by simp)).mp h
  have hc := (BallMoment.convex (Y_law hf)) h h'
    (show 0 ≤ (1+t)/2 by linarith [ht.1]) (show 0 ≤ (1-t)/2 by linarith [ht.2]) (by ring)
  rw [← pair_mix,show ((1+t)/2) • y + ((1-t)/2) • y = y by module,
    show ((1+t)/2) • z + ((1-t)/2) • -z = t • z by module] at hc
  exact hc

theorem shrink_horizontal (hf : EvenLaw f) (h : pair y z ∈ L (Y f)) (ht : t ∈ Icc (0:ℝ) 1) :
    pair (t • y) z ∈ L (Y f) := by
  have hh := BallMoment.symm (Y_law hf) _ h
  have h' : pair (-y) z ∈ L (Y f) :=
    (mem_L_of_norm f (x := -pair y z) (by simp) (by simp)).mp hh
  have hc := (BallMoment.convex (Y_law hf)) h h'
    (show 0 ≤ (1+t)/2 by linarith [ht.1]) (show 0 ≤ (1-t)/2 by linarith [ht.2]) (by ring)
  rw [← pair_mix,show ((1+t)/2) • z + ((1-t)/2) • z = z by module,
    show ((1+t)/2) • y + ((1-t)/2) • -y = t • y by module] at hc
  exact hc

theorem section_factor (hn : 0 < n) (hf : EvenLaw f) (y : Space n) (ht : 0 < t) :
    pair y (t • e n) ∈ L (Y f) ↔ t ≤ factor f (t⁻¹ • y) := by
  rw [← factor_mem hn hf _ ht.le,smul_inv_smul₀ ht.ne']

theorem section_iff (hn : 0 < n) (hf : EvenLaw f) (y : Space n) (ht : 0 < t) :
    pair y (t • e n) ∈ L (Y f) ↔ t ≤ a f y := by
  constructor
  · intro hx
    have ht' := ((section_factor hn hf y ht).mp hx).trans (factor_bounds hn hf _).2
    exact le_csSup (fiber_compact hn hf y).bddAbove (Or.inr ⟨⟨ht.le,ht'⟩,hx⟩)
  · intro hx
    have ha := ht.trans_le hx
    have hc := shrink_vertical hf (a_top hn hf ha)
      (show t / a f y ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one ha).mpr hx⟩)
    rwa [smul_smul,div_mul_cancel₀ _ ha.ne'] at hc

theorem section_norm (hn : 0 < n) (hf : EvenLaw f) (y : Space n) (hz : z ≠ 0) :
    pair y z ∈ L (Y f) ↔ ‖z‖ ≤ a f y := by
  rw [← section_iff hn hf y (norm_pos_iff.mpr hz)]
  exact mem_L_of_norm f (by simp) (by simp [norm_smul,norm_e hn])

theorem a_measurable (hn : 0 < n) (hf : EvenLaw f) : Measurable (a f) := by
  refine measurable_of_Ici fun t => ?_
  by_cases ht : 0 < t
  · rw [show a f ⁻¹' Ici t = (fun y : Space n => pair y (t • e n)) ⁻¹' L (Y f)
      from Set.ext fun y => (section_iff hn hf y ht).symm]
    exact (BallMoment.measurableSet (Y_law hf)).preimage
      (continuous_pair.comp (by fun_prop : Continuous (fun y : Space n => (y,t • e n)))).measurable
  · rw [show a f ⁻¹' Ici t = univ from Set.eq_univ_of_forall fun y =>
        (le_of_not_gt ht).trans (a_nonneg hn hf y)]
    exact MeasurableSet.univ

theorem back_measurable (hn : 0 < n) (hf : EvenLaw f) : Measurable (back f) :=
  (a_measurable hn hf).inv.smul measurable_id

theorem factor_back (hn : 0 < n) (hf : EvenLaw f) (ha : 0 < a f y) :
    factor f (back f y) = a f y := by
  have h1 := (section_factor hn hf y ha).mp (a_top hn hf ha)
  change a f y ≤ factor f (back f y) at h1
  have hr := factor_pos hn hf (back f y)
  apply le_antisymm _ h1
  apply (section_iff hn hf _ hr).mp
  have hm := (factor_mem hn hf (back f y) hr.le).mpr le_rfl
  have hs := shrink_horizontal hf hm (show a f y / factor f (back f y) ∈ Icc (0:ℝ) 1
    from ⟨by positivity,(div_le_one hr).mpr h1⟩)
  rw [smul_smul,div_mul_cancel₀ _ hr.ne',show a f y • back f y = y from smul_inv_smul₀ ha.ne' _] at hs
  exact hs

theorem push_back (hn : 0 < n) (hf : EvenLaw f) (ha : 0 < a f y) :
    push f (back f y) = y := by
  rw [push,factor_back hn hf ha,back,smul_inv_smul₀ ha.ne']

theorem w_back (hn : 0 < n) (hf : EvenLaw f) (ha : 0 < a f y) :
    w f (back f y) ≤ a f y ^ (2*n+2) := by
  simpa only [factor_back hn hf ha] using (factor_bounds hn hf (back f y)).1

theorem a_lower (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f)
    (hy : y ∈ dilate (lo n) (cube n)) : lo n ≤ a f y := by
  apply (section_iff (by omega) hf y (lo_pos hn)).mp
  apply (product_cubes hn hf hs).1
  apply cube_mono (lo_pos hn) (lo_le_inner hn)
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨pair z (e n), (pair_cube _ _).mpr ⟨hz,(mem_cube_iff _).mpr (by simp [e])⟩,
    (pair_smul _ _ _).symm⟩

theorem a_support (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (ha : 0 < a f y) :
    y ∈ dilate (hi n) (cube n) := by
  obtain ⟨v,hv,he⟩ := cube_mono (outer_pos n) (outer_le_hi hn)
    ((product_cubes hn hf hs).2 (a_top (by omega) hf ha))
  refine ⟨left v,((split_cube v).mp hv).1,?_⟩
  exact (congrArg left he).trans (left_pair _ _)

end Product
end CubeLocal
