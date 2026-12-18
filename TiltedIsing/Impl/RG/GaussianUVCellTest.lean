-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVCellFourier
public import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import all TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # The centered ultraviolet cell tested by a complex Fourier probe -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

/-- The tested coefficient on the centered cell is a finite sum of
Gaussian-deconvolved Fourier coefficients. -/
theorem packet8UVYkernel_cell_test (D : AdaptedInfraredCutoffData) (j : ℕ)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (a b : ℤˣ) (φ : ℝ × ℝ → ℂ)
    (hc : HasCompactSupport φ) :
    (∫ z : ℝ × ℝ in Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2),
      packet8UVYkernel D j L N a b z * packet7C3WardUVPeriodicTest 1 L φ (-z)) =
      ((L : ℂ)^2)⁻¹ * ∑ q ∈ packet8UVBox L N,
        let p := packet7C3WardPeriodicMode L q
        (φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ)) * packet8UVYcoeff D j L N a b q := by
  classical
  obtain ⟨S, hS⟩ := wardUVGrid_finite L hL φ hc
  let p := packet7C3WardPeriodicMode L
  let W (q : ℤ × ℤ) := φ (p q) * (Real.exp (((p q).1^2+(p q).2^2)/4) : ℂ)
  let e (q : ℤ × ℤ) (z : ℝ × ℝ) := Complex.exp (-Complex.I *
      ((2 * Real.pi / L * ((q.1 : ℝ) * z.1 + (q.2 : ℝ) * z.2) : ℝ) : ℂ))
  let Y := packet8UVYkernel D j L N a b
  have hTerm (q : ℤ × ℤ) (z : ℝ × ℝ) :
      packet7C3WardUVFourierTest 1 φ (p q) (-z) = W q * e q z := by
    unfold packet7C3WardUVFourierTest W e p packet7C3WardPeriodicMode
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_one]
    congr 2
    push_cast
    ring
  have hTest (z : ℝ × ℝ) :
      packet7C3WardUVPeriodicTest 1 L φ (-z) =
        ((L : ℂ)^2)⁻¹ * ∑ q ∈ S, W q * e q z := by
    simp only [packet7C3WardUVPeriodicTest, ← show p = packet7C3WardPeriodicMode L from rfl, hTerm]
    rw [tsum_eq_sum]
    intro q hq
    simp [W, hS q hq, p]
  simp_rw [hTest]
  change (∫ z : ℝ × ℝ in _, Y z * _) = ((L : ℂ)^2)⁻¹ *
    ∑ q ∈ packet8UVBox L N, W q * packet8UVYcoeff D j L N a b q
  have hPull (z : ℝ × ℝ) (v : ℂ) :
      Y z * (((L : ℂ)^2)⁻¹ * v) = ((L : ℂ)^2)⁻¹ * (Y z * v) := mul_left_comm _ _ _
  simp only [hPull]
  rw [integral_const_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · conv_rhs => rw [← Finset.mul_sum]
    congr 1
    have hCoeff (q : ℤ × ℤ) :
        (∫ z : ℝ × ℝ in Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2),
          Y z * (W q * e q z)) =
            W q * (if q ∈ packet8UVBox L N then packet8UVYcoeff D j L N a b q else 0) := by
      simp only [mul_left_comm (Y _), integral_const_mul]
      rw [packet8UVYkernel_cell_fourier D j hL N a b q]
    simp only [hCoeff, mul_ite, mul_zero, ← Finset.sum_filter]
    change (∑ q ∈ S.filter (· ∈ packet8UVBox L N), W q * packet8UVYcoeff D j L N a b q) = _
    apply Finset.sum_subset (fun q hq => (Finset.mem_filter.mp hq).2)
    intro q hq hqn
    have h : q ∉ S := fun hs => hqn (Finset.mem_filter.mpr ⟨hs, hq⟩)
    simp [W, p, hS q h]
  · intro q _
    have hY : Continuous Y := by unfold Y packet8UVYkernel; fun_prop
    have he : Continuous (e q) := by unfold e; fun_prop
    have hi : Continuous (fun z => Y z * (W q * e q z)) := hY.mul (continuous_const.mul he)
    simpa only [IntegrableOn] using
      (hi.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

end TiltedIsing.Impl.RG.Weak51
