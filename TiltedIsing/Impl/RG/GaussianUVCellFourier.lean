-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
import all TiltedIsing.Impl.Reference.PlaneRowCoordinates
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Fourier coefficients on the centered ultraviolet cell -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

private theorem cellFrequency (L : ℝ) (hL : 0 < L) (m : ℤ) :
    (∫ y in Ico (-(L/2)) (L/2),
      Complex.exp (-Complex.I * (((2 * Real.pi / L * m : ℝ) * y : ℝ) : ℂ))) =
      if m = 0 then (L : ℂ) else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  by_cases hm : m = 0
  · subst m
    simp [hL.le, show L / 2 - -(L / 2) = L by ring]
  · rw [if_neg hm]
    exact Packet7R1.oneD_char_integral_eq_zero L hL m hm

private theorem cellOrthogonality (L : ℝ) (hL : 0 < L) (n q : ℤ × ℤ) :
    (∫ z : ℝ × ℝ in Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2),
      Complex.exp (Complex.I *
        ((2 * Real.pi / L * ((n.1 : ℝ) * z.1 + (n.2 : ℝ) * z.2) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I *
        ((2 * Real.pi / L * ((q.1 : ℝ) * z.1 + (q.2 : ℝ) * z.2) : ℝ) : ℂ))) =
      if n = q then (L : ℂ)^2 else 0 := by
  have h (z : ℝ × ℝ) : Complex.exp (Complex.I *
        ((2 * Real.pi / L * ((n.1 : ℝ) * z.1 + (n.2 : ℝ) * z.2) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I *
        ((2 * Real.pi / L * ((q.1 : ℝ) * z.1 + (q.2 : ℝ) * z.2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (((2 * Real.pi / L * (q.1 - n.1 : ℤ) : ℝ) * z.1 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (((2 * Real.pi / L * (q.2 - n.2 : ℤ) : ℝ) * z.2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ => Complex.exp (-Complex.I * (((2 * Real.pi / L * (q.1 - n.1 : ℤ) : ℝ) * x : ℝ) : ℂ)))
    (fun y : ℝ => Complex.exp (-Complex.I * (((2 * Real.pi / L * (q.2 - n.2 : ℤ) : ℝ) * y : ℝ) : ℂ))),
    cellFrequency L hL, cellFrequency L hL]
  rcases n with ⟨n₁,n₂⟩
  rcases q with ⟨q₁,q₂⟩
  by_cases h₁ : q₁ = n₁ <;> by_cases h₂ : q₂ = n₂ <;>
    simp_all [sub_eq_zero, eq_comm, pow_two]

/-- Integration against the opposite character extracts precisely the
coefficient of the finite Y kernel. -/
theorem packet8UVYkernel_cell_fourier (D : AdaptedInfraredCutoffData) (j : ℕ)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (a b : ℤˣ) (q : ℤ × ℤ) :
    (∫ z : ℝ × ℝ in Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2),
      packet8UVYkernel D j L N a b z * Complex.exp (-Complex.I *
        ((2 * Real.pi / L * ((q.1 : ℝ) * z.1 + (q.2 : ℝ) * z.2) : ℝ) : ℂ))) =
      if q ∈ packet8UVBox L N then packet8UVYcoeff D j L N a b q else 0 := by
  classical
  have hcompact : IsCompact (Icc (-(L/2)) (L/2) ×ˢ Icc (-(L/2)) (L/2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  simp only [packet8UVYkernel, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_const_mul, cellOrthogonality L hL]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp [hL', mul_comm]
  · intro n _
    have hc : Continuous (fun z : ℝ × ℝ => packet8UVYcoeff D j L N a b n *
        Complex.exp (Complex.I *
          ((2 * Real.pi / L * ((n.1 : ℝ) * z.1 + (n.2 : ℝ) * z.2) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I *
          ((2 * Real.pi / L * ((q.1 : ℝ) * z.1 + (q.2 : ℝ) * z.2) : ℝ) : ℂ))) := by
      fun_prop
    simpa only [IntegrableOn, mul_assoc] using
      (hc.continuousOn.integrableOn_compact (μ := volume) hcompact).mono_set
        (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

end TiltedIsing.Impl.RG.Weak51
