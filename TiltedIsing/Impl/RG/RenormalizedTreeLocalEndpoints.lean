-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeAmplitude
import Mathlib.Tactic

/-!
# Prescribed local endpoints have the source Fourier multipliers

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; GMT20 §6.3, item (2),
https://arxiv.org/abs/1904.07526. In particular the local linear term has
multiplier q_a. This checks the −i in the spatial derivative convention
against the +i in the ordered Fourier transform.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Collapse of all positions leaves the Fourier test equal to one. -/
theorem renormalizedFourierTest_diagonal {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (a : ℝ × ℝ) :
    renormalizedFourierTest q (fun _ => a) = 1 := by
  simp [renormalizedFourierTest, sourceMomentumDot]

/-- The coordinate direction at a local quadratic endpoint has exactly
the canonical relative Fourier phase. -/
theorem renormalizedLocalDirection_phase
    (q : Fin 2 → ℝ × ℝ) (axis : Fin 2) (a : ℝ × ℝ) (t : ℝ) :
    renormalizedFourierTest q (fun i => a + t • renormalizedLocalDirection axis i) =
      Complex.exp (Complex.I *
        ((t * (if axis = 0 then (q 1).1 else (q 1).2) : ℝ) : ℂ)) := by
  unfold renormalizedFourierTest
  congr 2
  norm_cast
  fin_cases axis <;> simp [Fin.sum_univ_two, renormalizedLocalDirection, sourceMomentumDot] <;> ring

/-- Local derivative endpoints represent q_a, with no spurious factor i. -/
theorem renormalizedLocalDerivative_fourier
    (q : Fin 2 → ℝ × ℝ) (axis : Fin 2) (a : ℤ × ℤ) :
    renormalizedLocalDerivative axis (renormalizedFourierTest q) a =
      ((if axis = 0 then (q 1).1 else (q 1).2 : ℝ) : ℂ) := by
  unfold renormalizedLocalDerivative
  simp_rw [renormalizedLocalDirection_phase]
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const
    (if axis = 0 then (q 1).1 else (q 1).2)).ofReal_comp.const_mul Complex.I).cexp
  have hd' : deriv (fun t : ℝ => Complex.exp (Complex.I *
      ((t * (if axis = 0 then (q 1).1 else (q 1).2) : ℝ) : ℂ))) 0 =
      Complex.I * ((if axis = 0 then (q 1).1 else (q 1).2 : ℝ) : ℂ) := by
    simpa using hd.deriv
  rw [hd']
  simp [← mul_assoc]

/-- The local constant endpoint is the prescribed dimensionless ν times
the shell scale, as in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTreeAmplitude_quadraticConstant
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory)
    (h : ℕ) (ω : Fin 2) (q : Fin 2 → ℝ × ℝ) :
    renormalizedTreeAmplitude V₀ history (.quadraticConstant h ω) q =
      ((infraredScale (history.shellData h) h : ℝ) : ℂ) *
        (history.localCoefficients h).quadraticConstant ω := by
  simp [renormalizedTreeAmplitude, renormalizedTreeFunctional,
    renormalizedOutputFourierTest, renormalizedAnchorSum, renormalizedFourierTest_diagonal]

/-- The local slope endpoint is the prescribed v_a times q_a. -/
theorem renormalizedTreeAmplitude_quadraticSlope
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory)
    (h : ℕ) (ω axis : Fin 2) (q : Fin 2 → ℝ × ℝ) :
    renormalizedTreeAmplitude V₀ history (.quadraticSlope h ω axis) q =
      (history.localCoefficients h).quadraticSlope ω axis *
        ((if axis = 0 then (q 1).1 else (q 1).2 : ℝ) : ℂ) := by
  simp [renormalizedTreeAmplitude, renormalizedTreeFunctional,
    renormalizedOutputFourierTest, renormalizedAnchorSum, renormalizedLocalDerivative_fourier]

/-- The local quartic endpoint is the prescribed λ. -/
theorem renormalizedTreeAmplitude_quartic
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory)
    (h : ℕ) (q : Fin 4 → ℝ × ℝ) :
    renormalizedTreeAmplitude V₀ history (.quartic h) q =
      (history.localCoefficients h).quarticValue := by
  simp [renormalizedTreeAmplitude, renormalizedTreeFunctional,
    renormalizedOutputFourierTest, renormalizedAnchorSum, renormalizedFourierTest_diagonal]

end TiltedIsing.Impl.RG
