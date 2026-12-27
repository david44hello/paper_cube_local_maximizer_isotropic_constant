-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

private theorem integral_kernel {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    (∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (p * t ^ (p - 1))) = ENNReal.ofReal (R ^ p) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (r := p - 1)
    (by linarith)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hi
  rw [← ofReal_integral_eq_lintegral_ofReal (hi'.const_mul p)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht =>
      mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)), integral_const_mul,
    ← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero, mul_div_cancel₀ _ hp.ne']

private theorem along_support (hf : EvenLaw f) {x : Space n} (hx : x ∈ Function.support f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ Function.support f := by
  simpa using (support_convex hf) (show (0 : Space n) ∈ Function.support f from (peak_pos hf).ne')
    hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- On a uniform law Ball's radial operation recovers the closed support exactly. -/
theorem L_eq_support (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0) :
    L f = Function.support f := by
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  ext x
  change ENNReal.ofReal (w f 0) ≤ Convex.ballBodyIntegral p (w f) x ↔ x ∈ Function.support f
  rw [w_zero hf, ENNReal.ofReal_one, Convex.ballBodyIntegral_def]
  constructor
  · intro hx
    by_contra hout
    have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r • x ∉ Function.support f :=
      hc.continuousWithinAt (x := 1) (s := Iio 1)
        ((support_body hf he).compact.isClosed.isOpen_compl.mem_nhds (by simpa using hout))
    have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with r hr hr' using ⟨hr, hr'⟩
    obtain ⟨r, ⟨hr0, hr1⟩, hrout⟩ := (hr.and hev).exists
    apply (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one hr0.le hr1 hp)).not_ge
    refine hx.trans ?_
    rw [← integral_kernel hp hr0.le, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun t => ?_
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht)]
      by_cases htr : t ≤ r
      · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) r from ⟨ht, htr⟩)]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
          (mul_nonneg hp.le (Real.rpow_nonneg ht.le _)) (w_le_one hf _))
      · have hz : t • x ∉ Function.support f := by
          intro htx
          have h := along_support hf htx (show r / t ∈ Icc (0 : ℝ) 1 from
            ⟨(div_pos hr0 ht).le, (div_le_one ht).mpr (le_of_not_ge htr)⟩)
          rw [smul_smul, div_mul_cancel₀ _ ht.ne'] at h
          exact hrout h
        simp [w, Function.notMem_support.mp hz]
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
      exact bot_le
  · intro hx
    have hi := integral_kernel hp (show (0 : ℝ) ≤ 1 from zero_le_one)
    rw [Real.one_rpow, ENNReal.ofReal_one] at hi
    rw [← hi]
    refine le_trans ?_ (lintegral_mono_set (s := Ioc (0 : ℝ) 1) Ioc_subset_Ioi_self)
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    rw [w_eq_one_of_mem hf he (along_support hf hx ⟨ht.1.le, ht.2⟩), mul_one]

theorem uniform_L (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0) : f = unif (L f) := by
  rw [L_eq_support hf he]
  exact uniform_support hf he

end BallMoment
end CubeLocal
