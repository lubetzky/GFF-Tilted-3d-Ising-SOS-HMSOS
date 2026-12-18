-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant

/-! # Scalar normalization in one shell input

The field rescaling and kinetic subtraction preserve the zero scalar part of the normalized
incoming interaction. This is one algebraic ingredient of the finite shell telescope
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The rescaled, kinetic-subtracted input to an absorbed shell is scalar-free whenever the
incoming normalized potential is scalar-free. -/
theorem gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero
    (P : GMT20Parameters) (c L : ℝ) (z : ℂ)
    (V : Alg (irDim c L)) (hV : scalarPart V = 0) :
    scalarPart (gmt20NativeShellInput P c L z V) = 0 := by
  unfold gmt20NativeShellInput
  rw [scalarPart_rescaleEven, map_sub, hV]
  rw [GMT20Parameters.scalarPart_localQuadratic]
  simp

/-! The terminal integration uses `logNormalized` to remove the current vacuum scalar. -/

/-- Integrating a normalized logarithm extracts the inverse incoming vacuum scalar. The right
side is the raw Wick scalar on the same finite carrier; this factor is what participates in the
finite source-log telescope (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem integrate_logNormalized_scalarPart_eq_inv_mul
    {n : ℕ} (cov : Fin n → ℂ) (V : Alg n) (hV : scalarPart V ≠ 0) :
    scalarPart (integrate cov (logNormalized V)) =
      (scalarPart V)⁻¹ * scalarPart (partialWick cov (substitute V)) := by
  change scalarPart (partialWick cov
    (expTrunc (substitute (logNormalized V)))) = _
  have hExp : expTrunc (substitute (logNormalized V)) =
      (scalarPart V)⁻¹ • substitute V := by
    calc
      expTrunc (substitute (logNormalized V)) =
          substitute (expTrunc (logNormalized V)) := by
            simp only [expTrunc, map_sum, map_smul, map_pow]
      _ = _ := by rw [expTrunc_logNormalized hV]; simp
  rw [hExp]
  simp only [map_smul, smul_eq_mul]

/-- The terminal source ratio splits into the raw integrated ratio and the inverse incoming
vacuum ratio. This is the scalar factor that cancels against the preceding normalized history. -/
theorem integrate_logNormalized_ratio_eq_raw_mul_vacuum_ratio
    {m n : ℕ} (cov : Fin n → ℂ) (V : (Fin m → ℂ) → Alg n) (t : Fin m → ℂ)
    (hVt : scalarPart (V t) ≠ 0) (hV0 : scalarPart (V 0) ≠ 0) :
    scalarPart (integrate cov (logNormalized (V t))) /
      scalarPart (integrate cov (logNormalized (V 0))) =
    (scalarPart (V 0) / scalarPart (V t)) *
      (scalarPart (partialWick cov (substitute (V t))) /
        scalarPart (partialWick cov (substitute (V 0)))) := by
  rw [integrate_logNormalized_scalarPart_eq_inv_mul cov (V t) hVt,
    integrate_logNormalized_scalarPart_eq_inv_mul cov (V 0) hV0]
  by_cases hp0 : scalarPart (partialWick cov (substitute (V 0))) = 0
  · simp [hp0]
  · field_simp [hVt, hV0, hp0]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
