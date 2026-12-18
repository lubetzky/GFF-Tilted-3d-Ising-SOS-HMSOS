-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 TwoBlock

/-- A finite-mass ordinary track with the receiving readout supplies
the Haar-restored coordinate series used by the Ward mergers. -/
theorem wardOrdinaryRows_rootedReadout_of_mass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (L R κ A : ℝ) (j : ℕ)
    (hR : 0 < R) (hκ : 0 ≤ κ) (hA : 0 < A) :
    let c := packet7InitialRadius D
    let T := c/2*L
    ∀ [Fact (0 < T)] [Fact (0 < R*T)]
      (U : NativePositionWords labels) (X : Field D L),
      (∀ l i, (labels.directions 0 l i).length ≤ 2) →
      nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) (U 0) < ⊤ →
    let Q := nativeReceivingLowModeProjection c L j
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    (∀ read : Field D L →ₗ[ℂ] ℂ,
      (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 l) (labels.directions 0 l) (U 0 l))) (read (Q X))) →
    let Y l := rootedJetWord D L (labels.colors 0 l) (labels.directions 0 l)
      (referenceUV_restoreCoefficient T (U 0 l))
    (∀ l, IsFiniteMeasure (U 0 l).variation) ∧
    (∀ v, Summable (fun l => ‖(basis _).coord v (Q (Y l))‖)) ∧
    (∀ v, HasSum (fun l => (basis _).coord v (Q (Y l))) ((basis _).coord v (Q X))) := by
  intro c T _ _ U X hDirs hMass Q a hRead Y
  have hY (l : I 0) : Y l =
      nativeSuccessorPairedJetWord c L T a (labels.colors 0 l) (labels.directions 0 l) (U 0 l) :=
    rootedJetWord_restoreCoefficient D L _ _ _
  refine ⟨fun l => ?_, fun v => ?_, fun v => ?_⟩
  · exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ A R R hκ hA hR
      (labels.positive 0 l) (labels.directions 0 l) (U 0 l)
      ((ENNReal.le_tsum l).trans_lt hMass)
  · simpa only [hY] using summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0)
      c L T κ A R j hκ hA hR a (labels.colors 0) (labels.directions 0) hDirs (U 0) hMass v
  · simpa only [hY] using hasSum_maskedCoord_of_maskedReads c L j
      (fun l => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 l) (labels.directions 0 l) (U 0 l)) X hRead v

end TiltedIsing.Impl.RG.Weak51.WardMerger
