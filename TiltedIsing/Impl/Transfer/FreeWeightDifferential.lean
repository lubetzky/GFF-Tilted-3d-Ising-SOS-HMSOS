-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightRootClassification
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # The real derivative of the source free dispersion -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

/-- The differential of the source free dispersion at `p` (§5.5.3 [`sec:fixed-sector-limit`]). -/
noncomputable def freeDispersionDifferential (ρ : OpenDensitySimplex) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
    ((freeWeights ρ 1 : ℂ) * Complex.I * Complex.exp ((p.1 : ℂ) * Complex.I))) +
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
    ((freeWeights ρ 2 : ℂ) * Complex.I * Complex.exp ((p.2 : ℂ) * Complex.I)))

private theorem phase_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) x := by
  have hinner : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
    simpa [mul_comm] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul Complex.I
  convert (Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).comp x hinner using 1
  · funext t
    simp [Function.comp_def, mul_comm]
  · ring

/-- The explicit differential is the derivative of the source dispersion. -/
theorem freeDispersion_hasFDerivAt (ρ : OpenDensitySimplex) (p : ℝ × ℝ) :
    HasFDerivAt (freeDispersion (freeWeights ρ)) (freeDispersionDifferential ρ p) p := by
  have h₁ := (phase_hasDerivAt p.1).const_mul (freeWeights ρ 1 : ℂ)
  have h₂ := (phase_hasDerivAt p.2).const_mul (freeWeights ρ 2 : ℂ)
  have h₁' : HasFDerivAt (fun k : ℝ × ℝ =>
      (freeWeights ρ 1 : ℂ) * Complex.exp ((k.1 : ℂ) * Complex.I))
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
        ((freeWeights ρ 1 : ℂ) * Complex.I * Complex.exp ((p.1 : ℂ) * Complex.I))) p := by
    convert h₁.hasFDerivAt.comp p hasFDerivAt_fst using 1 <;>
      ext <;> simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  have h₂' : HasFDerivAt (fun k : ℝ × ℝ =>
      (freeWeights ρ 2 : ℂ) * Complex.exp ((k.2 : ℂ) * Complex.I))
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
        ((freeWeights ρ 2 : ℂ) * Complex.I * Complex.exp ((p.2 : ℂ) * Complex.I))) p := by
    convert h₂.hasFDerivAt.comp p hasFDerivAt_snd using 1 <;>
      ext <;> simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  have hconst : HasFDerivAt (fun _ : ℝ × ℝ => (1 : ℂ))
      (0 : (ℝ × ℝ) →L[ℝ] ℂ) p := hasFDerivAt_const _ _
  convert (hconst.add h₁').add h₂' using 1
  · rfl
  · simp [freeDispersionDifferential]

/-- Determinant of the real Jacobian of the actual source dispersion. Its columns are
the images of the two coordinate vectors under `fderiv`, and its rows are real and imaginary
parts. This is the simple-zero convention in §5.5.3 [`sec:fixed-sector-limit`]. -/
noncomputable def freeDispersionJacobianDeterminant (ρ : OpenDensitySimplex) (p : ℝ × ℝ) : ℝ :=
  let A := fderiv ℝ (freeDispersion (freeWeights ρ)) p
  (A (1, 0)).re * (A (0, 1)).im - (A (0, 1)).re * (A (1, 0)).im

/-- The actual Jacobian determinant equals the usual explicit trigonometric expression. -/
theorem freeDispersionJacobianDeterminant_eq (ρ : OpenDensitySimplex) (p : ℝ × ℝ) :
    freeDispersionJacobianDeterminant ρ p =
      freeWeights ρ 1 * freeWeights ρ 2 * Real.sin (p.2 - p.1) := by
  rw [freeDispersionJacobianDeterminant, (freeDispersion_hasFDerivAt ρ p).fderiv]
  simp [freeDispersionDifferential, Complex.exp_ofReal_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_sub]
  <;> ring

end TiltedIsing.Impl.Transfer
