-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import Mathlib.Tactic

/-! # Quartic mesh error on mixed-degree ordinary families -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- Each retained row satisfies the quartic mesh bound, including rows
whose field degree differs from four. -/
theorem nativePositionQuarticContact_meshError_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (hMode : ∀ w : ℤˣ, irEquiv (packet7InitialRadius D) L (⟨(0,0),h⟩,w) ∈
      lowShellModes (packet7InitialRadius D) L j)
    {n : ℕ} (colors : Fin n → Bool × Bool) (dirs : Fin n → List (Fin 2))
    (trim : NativePositionTrim n 0 dirs)
    (row : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure row.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let C := Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
      2 * Real.pi) / (T*r*ρ^4))
    let mass := ordinaryJetMass T κ ρ (r/2) r dirs row
    mass < ⊤ →
    ‖packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a colors dirs row)) -
      (Q.sqrtDisc : ℂ)^2 * nativePositionContactAmplitude (m := 0) trim
        (nativePositionTrimGeometryT T r hr) colors 1 row
        (.inr nativePositionLocalQuarticColors)‖ₑ ≤ ENNReal.ofReal C * mass := by
  classical
  intro c T Q a C mass hMass
  by_cases hn : n = 4
  · subst n
    have hUnit : nativeJetFamilyMass (fun _ : Unit => 4) T κ ρ (r/2) r
        (fun _ => dirs) (fun _ => row) < ⊤ := by
      simpa only [nativeJetFamilyMass, nativeJetMass_zeroSources, tsum_fintype,
        Finset.univ_unique, Finset.sum_singleton] using hMass
    have hBound := (nativePositionQuarticContact_labelledFamily_meshError
      D hL j κ ρ r hr hκ hρ hFine h hMode (fun _ : Unit => colors)
      (fun _ => dirs) (fun _ => trim) (fun _ => row) hUnit).2
    simpa only [C, c, T, Q, a, nativeJetFamilyMass, nativeJetMass_zeroSources, tsum_fintype,
      Finset.univ_unique, Finset.sum_singleton] using hBound
  · have hRead := nativeSquareQuarticPairedJet_eq_zero_of_degree_ne hn c L T j a h hMode
      colors dirs row
    have hd : n ≠ nativePositionLocalWordLabels.degree 0
        (.inr nativePositionLocalQuarticColors) := hn
    simp [hRead, nativePositionContactAmplitude, hd]

end TiltedIsing.Impl.Reference.Packet7R1
