-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-! # Antiperiodic phases of the actual UV shell

GMT20 (4.7)–(4.8). Translating one lift by a period multiplies
the finite Fourier shell by precisely the sign of the corresponding
term in the antiperiodic image series.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The twist in the actual antiperiodic Fourier phase equals the
sign used by the planar image series. -/
theorem referenceTorus_rawPhase_add_image (L : ℝ) (hL : 0 < L)
    (k n : ℤ × ℤ) (x : ℝ × ℝ) :
    Complex.exp (referenceDensityTorusRawFourierPhase L k
        (x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))) =
      referenceDensityTorusImageSign n * Complex.exp (referenceDensityTorusRawFourierPhase L k x) := by
  have hphase :
      referenceDensityTorusRawFourierPhase L k
        (x + (L * (n.1 : ℝ), L * (n.2 : ℝ))) =
      ((-(n.1 * k.1 + n.2 * k.2) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        ((n.1 + n.2 : ℤ) : ℂ) * (-(Real.pi : ℂ) * Complex.I) +
        referenceDensityTorusRawFourierPhase L k x := by
    unfold referenceDensityTorusRawFourierPhase referenceDensityShellMomentum
      referenceDensityPhysicalModeMomentum referenceDensityModeCoordinate
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hphase, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    one_mul, Complex.exp_int_mul]
  have hneg : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hneg, neg_one_zpow_eq_ite, referenceDensityTorusImageSign]

/-- The finite Fourier shell descends with the same two-direction
twist as the image sum, without a restriction on the lifted points. -/
theorem referenceTorus_finiteShell_add_image (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (ω : Bool) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    referenceDensityFiniteTorusShellKernel L hL N h ω
        (x + (L * (n.1 : ℝ), L * (n.2 : ℝ))) =
      referenceDensityTorusImageSign n * referenceDensityFiniteTorusShellKernel L hL N h ω x := by
  simp only [referenceDensityFiniteTorusShellKernel, referenceTorus_rawPhase_add_image L hL,
    mul_assoc, ← Finset.mul_sum]
  ring

end TiltedIsing.Impl.RG
