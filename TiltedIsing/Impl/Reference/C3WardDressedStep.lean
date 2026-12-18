-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardDressedMoments
import all TiltedIsing.Impl.Reference.C3FixedStopGaussian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The signed two-label split at a dressed C.3 shell

Each mark follows the same field substitution as the ordinary input.
The four moments share the kinetic determinant, which cancels from the
connected quotient before the normalized retained step is taken.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At any guarded stop of the actual tested history, even incoming
coefficients and the ordinary kinetic guard give the signed shell plus
retained identity for both chirality labels. -/
theorem packet7C3WardTestedTerminal_step_of_even_and_guards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    let W := packet7C3WardAbsorbedWeight G g L j (A j)
    let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (A k)
    ‖z‖ < 1 → scalarPart (V j L) = 0 →
    (∀ S : Finset (Fin (4 * irDim c L)), ¬ Even S.card →
      (basis _).repr (V j L - K) S = 0 ∧ (basis _).repr (A j).1 S = 0 ∧
      (basis _).repr (A j).2.1 S = 0 ∧ (basis _).repr (A j).2.2 S = 0) →
    scalarPart W.ordinary ≠ 0 → scalarPart (T j).ordinary ≠ 0 →
    scalarPart (T (j+1)).ordinary ≠ 0 →
      packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ j =
        packet7C3WardTestedShellScalar G g L ω₁ ω₂ a₁ a₂ j +
          packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ (j+1) := by
  intro P c V z K A W T hz hV hEven hW hT hT'
  let C := P.shellCovariance c L j z
  let D := packet7C3RetainedCovariance G L (j+1)
  let χ i := (P.irCutoff c j (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
  let δ := ∏ i, (1 + z * χ i)
  have hδ : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => packet7C3_ratioGuard P c j z hz _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1+z)⁻¹) (n := 2) (by decide)
  let R := torus (fun _ : Fin (4*irDim c L) => a)
  let Y := R (V j L - K)
  let B := (R (A j).1, R (A j).2.1, R (A j).2.2)
  let Q := packet7C3IntegrateMarks (C + D) Y B
  have hRescale (X : Alg (irDim c L))
      (he : ∀ S, ¬ Even S.card → (basis _).repr X S = 0) :
      rescaleEven (1+z)⁻¹ X = R X := by
    rw [← ha]
    exact packet7C3Ward_rescaleEven_eq_substitution a X he
  have hW' : W = packet7C3IntegrateMarks C Y B := by
    change packet7C3IntegrateMarks C (rescaleEven (1+z)⁻¹ (V j L-K))
      (rescaleEven (1+z)⁻¹ (A j).1, rescaleEven (1+z)⁻¹ (A j).2.1,
        rescaleEven (1+z)⁻¹ (A j).2.2) = _
    rw [hRescale _ (fun S h => (hEven S h).1),
      hRescale _ (fun S h => (hEven S h).2.1),
      hRescale _ (fun S h => (hEven S h).2.2.1),
      hRescale _ (fun S h => (hEven S h).2.2.2)]
  have hTNext : T (j+1) = packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks := by
    change packet7C3IntegrateMarks D (V (j+1) L) (A (j+1)) =
      packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    rw [packet7C3WardAbsorbedWeight_ordinary G g L j (A j)]
    rfl
  have hMoment (X : Alg (irDim c L)) :
      scalarPart (partialWick (packet7C3RetainedCovariance G L j)
        (expTrunc (substitute (V j L)) * substitute X)) =
        δ * scalarPart (partialWick (C+D) (expTrunc (substitute Y) * substitute (R X))) :=
    packet7C3WardDressedMoment_eq_of_fieldSubstitution G L hL j z a hz ha (V j L) X hV
  have h₀ : scalarPart (T j).ordinary = δ * scalarPart Q.ordinary := by
    simpa only [T, Q, packet7C3IntegrateMarks, map_one, mul_one] using hMoment 1
  have h₁ : scalarPart (T j).left = δ * scalarPart Q.left := by
    exact hMoment (A j).1
  have h₂ : scalarPart (T j).right = δ * scalarPart Q.right := by
    exact hMoment (A j).2.1
  have h₁₂ : scalarPart (T j).mixed = δ * scalarPart Q.mixed := by
    simpa only [T, Q, packet7C3IntegrateMarks, B, map_add, map_mul] using
      hMoment ((A j).2.2 + (A j).1 * (A j).2.1)
  have hQ : scalarPart Q.ordinary ≠ 0 := by
    intro h
    exact hT (h₀.trans (by rw [h, mul_zero]))
  have h₁ := (T j).scalarPart_mixedLog_eq_of_sharedFactor Q δ hδ hQ h₀ h₁ h₂ h₁₂
  have h₂ := packet7C3WardIntegrateMarks_mixedLog_add_of_guards C D Y B
  change scalarPart (T j).mixedLog = scalarPart W.mixedLog + scalarPart (T (j+1)).mixedLog
  rw [h₁, hTNext, hW'] at ⊢
  rw [hTNext, hW'] at hT'
  rw [hW'] at hW
  exact h₂ hW hT' hQ

end TiltedIsing.Impl.Reference
