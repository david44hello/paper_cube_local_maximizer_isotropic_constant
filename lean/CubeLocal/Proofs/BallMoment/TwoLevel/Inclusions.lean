-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.TwoLevel.Decay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

theorem kernel_Ioc {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc (0 : ℝ) R) ∧
      (∫ t in Ioc (0 : ℝ) R, t ^ (p - 1)) = R ^ p / p := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)), ?_⟩
  rw [← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

/-- The lower inclusion uses only log concavity and the height of a single level. -/
theorem lower_inclusion (hn : 0 < n) (hf : EvenLaw f) {u : ℝ} (hu : 0 < u) :
    dilate (Real.exp (-u / ((n : ℝ) + 2))) (level f u) ⊆ L f := by
  rintro _ ⟨x, hx, rfl⟩
  change Real.exp (-u / ((n : ℝ) + 2)) • x ∈ L f
  by_cases hz : x = 0
  · rw [hz, smul_zero]
    exact interior_subset (zero_interior hn hf)
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  have hi := ray_integrable hn hf hz
  have h0 : (0 : Space n) ∈ level f u := mem_of_mem_nhds (level_nhds hf hu)
  have hle : Real.exp (-u) / p ≤ ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * w f (t • x) := by
    calc
      _ = ∫ t in Ioc (0 : ℝ) 1, t ^ (p - 1) * Real.exp (-u) := by
        rw [integral_mul_const, (kernel_Ioc hp zero_le_one).2, Real.one_rpow]
        ring
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, t ^ (p - 1) * w f (t • x) := by
        refine setIntegral_mono_on ((kernel_Ioc hp zero_le_one).1.mul_const _)
          (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc (fun t ht => ?_)
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1.le _)
        apply (level_iff_w hf).mp
        simpa using (level_body hf hu).convex h0 hx (sub_nonneg.mpr ht.2) ht.1.le
          (sub_add_cancel 1 t)
      _ ≤ _ := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (w_nonneg hf _))
        Ioc_subset_Ioi_self.eventuallySubset
  rw [smul_mem_iff hn hf hz (Real.exp_pos _).le, ← Real.rpow_le_rpow_iff
    (Real.exp_pos _).le (rho_pos hn hf hz).le hp, ← Real.exp_mul, div_mul_cancel₀ _ hp.ne']
  change Real.exp (-u) ≤ rho f x ^ ((n : ℝ) + 2)
  rw [rho_rpow hn hf hz, mul_comm]
  exact (div_le_iff₀ hp).mp hle

namespace TwoLevelData
variable (D : TwoLevelData f s h)
include D

theorem ray_tail (hx : UnitRay f x) {t : ℝ} (ht : 1 ≤ t) :
    t ^ (((n : ℝ) + 2) - 1) * w f (t • x) ≤ t ^ (-1 - 1 / (2 * h)) := by
  let p := (n : ℝ) + 2
  let q := p + 1 / (2 * h)
  have hh := D.h_pos
  have hq : 0 ≤ q := by unfold q p; positivity
  have hqh : q * h ≤ 1 - s := by
    rw [show q = p + 1 / (2 * h) from rfl, add_mul,
      show 1 / (2 * h) * h = 1 / 2 by field_simp]
    unfold p
    linarith [D.hp_small, D.s_small]
  have hw := D.tail_mono hx le_rfl ht hq hqh
  rw [Real.one_rpow, one_mul] at hw
  have ht0 := zero_lt_one.trans_le ht
  calc
    _ = t ^ (-1 - 1 / (2 * h)) * (t ^ q * w f (t • x)) := by
      rw [← mul_assoc, ← Real.rpow_add ht0]
      congr 2
      unfold q p
      ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (hw.trans (w_le_one D.law _))

theorem rho_upper (hx : UnitRay f x) : rho f x ≤ 1 + 2 * h := by
  have hh := D.h_pos
  have hf := D.law
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  let g := fun t : ℝ => t ^ (p - 1) * w f (t • x)
  have hi : IntegrableOn g (Ioi (0 : ℝ)) := ray_integrable D.n_pos hf hx.ne_zero
  have hi₁ := hi.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hi₂ := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hinner : (∫ t in Ioc (0 : ℝ) 1, g t) ≤ 1 / p := by
    have hk := kernel_Ioc hp zero_le_one
    rw [Real.one_rpow] at hk
    rw [← hk.2]
    exact setIntegral_mono_on hi₁ hk.1 measurableSet_Ioc (fun t ht =>
      mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (w_le_one hf _))
  have houter : (∫ t in Ioi (1 : ℝ), g t) ≤ 2 * h := by
    have ha : -1 - 1 / (2 * h) < -1 := sub_lt_self _ (by positivity)
    calc
      _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-1 - 1 / (2 * h)) :=
        setIntegral_mono_on hi₂ (integrableOn_Ioi_rpow_of_lt ha zero_lt_one)
          measurableSet_Ioi fun t ht => D.ray_tail hx (mem_Ioi.mp ht).le
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow]
        rw [show -1 - 1 / (2 * h) + 1 = -(1 / (2 * h)) by ring]
        field_simp
  apply (Real.rpow_le_rpow_iff (rho_pos D.n_pos hf hx.ne_zero).le (by positivity) hp).mp
  calc
    _ = p * ((∫ t in Ioc (0 : ℝ) 1, g t) + ∫ t in Ioi (1 : ℝ), g t) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
        Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact rho_rpow D.n_pos hf hx.ne_zero
    _ ≤ p * (1 / p + 2 * h) := mul_le_mul_of_nonneg_left (add_le_add hinner houter) hp.le
    _ = 1 + p * (2 * h) := by rw [mul_add, mul_one_div, div_self hp.ne']
    _ ≤ _ := by
      have hpow := one_add_mul_le_pow (by linarith : -(2 : ℝ) ≤ 2 * h) (n + 2)
      rw [← Real.rpow_natCast] at hpow
      push_cast at hpow
      exact hpow

theorem upper_inclusion : L f ⊆ dilate (1 + 2 * h) (level f 1) := by
  intro y hy
  by_cases hz : y = 0
  · exact ⟨0, mem_of_mem_nhds (level_nhds D.law zero_lt_one), (smul_zero _).trans hz.symm⟩
  obtain ⟨a, x, ha, hx, rfl⟩ := unitRay_exists D.law hz
  have hle := ((smul_mem_iff D.n_pos D.law hx.ne_zero ha.le).mp hy).trans (D.rho_upper hx)
  have hh := D.h_pos
  have hp : 0 < 1 + 2 * h := by positivity
  refine ⟨(a / (1 + 2 * h)) • x, (hx.level_iff D.law (div_pos ha hp).le).mpr
    ((div_le_one hp).mpr hle), ?_⟩
  change (1 + 2 * h) • ((a / (1 + 2 * h)) • x) = a • x
  rw [smul_smul, mul_div_cancel₀ _ hp.ne']

theorem inclusions :
    dilate (Real.exp (-s / ((n : ℝ) + 2))) (level f s) ⊆ L f ∧
      L f ⊆ dilate (1 + 2 * h) (level f 1) :=
  ⟨lower_inclusion D.n_pos D.law D.s_pos, D.upper_inclusion⟩

end TwoLevelData

end BallMoment
end CubeLocal
