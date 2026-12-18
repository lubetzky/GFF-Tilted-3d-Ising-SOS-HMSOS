-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.SquareChartFirstTrimMasked
import Mathlib.Tactic

/-! # The exact finite contact removed by a shared torus first-order trim -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The common quartic or marked first-order Taylor rows remove the
finite image-signed zeroth moment at their chosen pin. Restoring that
amplitude restores the original receiving-mask coordinate, using the
same positions and image signs as the Taylor branches. -/
theorem nativePositionTorusFirstTrim_maskedCoord_of_weighted
    {f m : ℕ} (c L T r κ : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (j : ℕ) (a : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let W (d : Fin f → List (Fin 2)) := nativeSuccessorPairedJetWord c L T a β d
    let geom := nativePositionTrimGeometryT T r hr
    let rows := nativePositionFirstTaylorRow (geom.firstLift pin) (geom.firstSigned pin U)
    let zeroth := nativePositionTrimFirstContact geom pin U
    (∀ Z, read (Q Z) = read Z) →
    (∑ k, read (Q (W (nativeSquareFirstTrimDirs k) (rows k)))) =
      read (Q (W (fun _ => []) U)) -
        (T : ℂ)^2 * (nativeCenteredRetainedRead c L T a read f β 0 * zeroth) := by
  intro Q read W geom rows zeroth hMask
  obtain ⟨b, J, _, hRows, _, hBound, _, hTaylor⟩ :=
    exists_nativeJetSquareFirstTrimBranches c L T r κ hr hκ pin
  have hRow : J U = rows := (hRows U).2
  have hb : b U = zeroth := (hRows U).1
  have (k : Fin f × Fin 2) : IsFiniteMeasure (J U k).variation := by
    let : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
    constructor
    have hMass := (hBound U k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU)
    refine lt_of_le_of_lt ?_ hMass
    rw [← lintegral_one]
    exact lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le ((r/2)*T) κ hκ.le ((r/2) • x))
  rw [← hb, ← hRow]
  refine nativeSquareFirstTrim_maskedCoord_of_branches c L T j a β u hNeutral pin (b U)
    U (J U) (J U) hMask (fun _ => rfl) ?_
  let basisDirection : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  have hDirs (k : Fin f × Fin 2) (l : Fin f) :
      (nativeSquareFirstTrimDirs k l).map basisDirection =
        if l = k.1 then [basisDirection k.2] else [] := by
    by_cases hl : l = k.1 <;> simp [nativeSquareFirstTrimDirs, hl]
  have h := hTaylor U hU a β read
  dsimp only at h ⊢
  simp_rw [← show basisDirection = ![(1,0),(0,1)] from rfl, hDirs]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
