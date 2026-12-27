-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Transport.Join
public import CubeLocal.Proofs.Return
public import CubeLocal.Proofs.Neumann

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Transport
open Matrix
variable {n : ℕ} {f g : Density n}

theorem sq_le_phi (hn : 2 ≤ n) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) : d^2 ≤ phi n d := by
  rcases hd.eq_or_lt with rfl | hp
  · norm_num [phi]
  by_cases h : n = 2
  · have hlog : 1 ≤ Real.log (Real.exp 1 + 1 / d) := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    simpa [phi, hp.ne', h] using mul_le_mul_of_nonneg_left hlog (sq_nonneg d)
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 + 2 / (n:ℝ) ≤ 2 := by
      have := (div_le_one (by linarith : (0:ℝ) < n)).mpr hn'
      linarith
    simpa [phi, hp.ne', h, Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge hp hu h₁

def fixedConstant := 2 * (23 + 4 * Heat.timeConstant)

theorem fixedConstant_pos : 0 < fixedConstant := by
  unfold fixedConstant
  have := Heat.timeConstant_pos
  positivity

/-- The fixed cube transport bound, with a constant independent of dimension. -/
theorem fixed_cube (hn : 2 ≤ n) (hf : EvenLaw f)
    (hd : tv f (unif (cube n)) < 1 / (64 * (n : ℝ)^2)) :
    w2sq f (unif (cube n)) ≤ fixedConstant * phi n (tv f (unif (cube n))) := by
  let d := tv f (unif (cube n))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hu : d ≤ 1 := hd.le.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  have hs := sq_le_phi hn (tv_nonneg _ _) hu
  obtain ⟨z, _, hm, hz, ht, μ, hm₁, hm₂, hi, hc⟩ := returned_law_witness_23 n hn f hf hd
  have hb : 1 ≤ Heat.returnedFactor n := by
    unfold Heat.returnedFactor
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨ν, hn₁, hn₂, hj, he⟩ := Neumann.comparison_coupling hb hm hz
  have hh := Heat.returned_time_bound hn hm hz ht
  have ha : (∫ p, cost p ∂μ) ∈ costs f z := ⟨μ, hm₁, hm₂, hi, rfl⟩
  have hb' : (∫ p, cost p ∂ν) ∈ costs z (unif (cube n)) := ⟨ν, hn₁, hn₂, hj, rfl⟩
  refine (joined_le hf (cube_body _).evenLaw ha hb').trans ?_
  unfold fixedConstant
  linarith only [hc, he, hh, hs]

end Transport
end CubeLocal
