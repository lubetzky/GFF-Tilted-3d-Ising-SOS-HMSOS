-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation

import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartInitialFieldBalance
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksWordSymmetry
import Mathlib.Tactic

/-! # Laws of the actual corrected native endpoint -/

public section

open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Lozenge Weak51

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The native corrected endpoint has the actual exterior permutation
law and vanishes in all degrees excluded by the positive source carrier. -/
theorem routeB_correctedSource_law (T : Packet8NativeTrajectoryAt hb hx w d) :
    SourceLaw (fun e => T.correctedSource (e.1 :: e.2)) := by
  intro e n a x
  refine ⟨fun σ => T.correctedSource_cons_comp e.1 e.2 a x σ, ?_⟩
  intro h
  by_cases hdeg : 2 ≤ n
  · by_cases heven : Even n
    · exact T.correctedSource_eq_zero_of_unbalanced _ a x (fun hb => h ⟨hdeg, heven, hb⟩)
    · exact T.correctedSource_cons_eq_zero_of_odd _ _ heven a x
  · letI fieldOrder : LinearOrder FieldOccurrence :=
      inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
    rcases e with ⟨f, fs⟩
    have hs (r : ℕ) (D : JetKernelOneStepColorDatum r) (K : Fin r → Raw) :
        sourceRGRawColorContraction
          (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)) r D K n a x = 0 :=
      sourceRGRawColorContraction_eq_zero_of_ne_degree _ D K a x
        (fun he : n = D.external => hdeg (he.symm ▸ (show 2 ≤ D.external from D.nonconstant)))
    have hu : firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs) n a x = 0 := by
      unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
      have hzero : (fun U : CoefficientRgFiniteSource
          (coefficientRgSourceTupleSupport (f :: fs).get) =>
          coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n a x) = fun _ => 0 := by
        funext U
        simp [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, hdeg]
      dsimp only
      rw [hzero, iteratedFDeriv_fun_zero]
      simp
    let U : SourceWord → Raw
      | [] => T.outerInput.value
      | q :: qs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (q, qs)
    have hU : U (f :: fs) n a x = 0 := hu
    change orderedField (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer))
      U (f :: fs) n a x = 0
    simp only [orderedField, hU, hs, allocate, mul_zero, Finset.sum_const_zero,
      tsum_zero, add_zero]

/-- Ordered source permutations fix the native endpoint, with distinct
positions for repeated occurrences of the same edge. -/
theorem routeB_correctedSource_sourceSymmetry (T : Packet8NativeTrajectoryAt hb hx w d)
    (a c : {x : ℝ // 0 < x}) (R : ℝ≥0) (hR : 0 < R)
    (hM : firstBulkSourceMarkedNorm T.bulk a c R < ⊤) :
    KernelChart.sourceSymmetry (fun e => T.correctedSource (e.1 :: e.2)) := by
  intro m e π
  have hf (v : Fin (m + 1) → CoefficientRgEdge) :
      List.ofFn v = v 0 :: List.ofFn (v ∘ Fin.succ) := List.ofFn_succ
  change T.correctedSource ((e ∘ π) 0 :: List.ofFn ((e ∘ π) ∘ Fin.succ)) =
    T.correctedSource (e 0 :: List.ofFn (e ∘ Fin.succ))
  rw [← hf (e ∘ π), ← hf e]
  exact P188.correctedSource_ofFn_comp_perm T a c R hR hM e π

/-- The common spatial translation of the literal corrected word gives
the anchor formulation consumed by Item 5. -/
theorem routeB_correctedSource_translation_of_covariant
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource) :
    SourceTranslation T.outer.shell.p (fun e => T.correctedSource (e.1 :: e.2)) := by
  intro m e f t hef n a x
  have hh (i : Fin (m + 1)) : f i = physicalT2ShiftEdge t (e i) := by
    refine Prod.ext ?_ (hef i).1
    have ha : anchor (f i) = anchor (physicalT2ShiftEdge t (e i)) :=
      (hef i).2.trans (physicalT2_anchor_shift t (e i)).symm
    simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord] at ha
    exact Prod.ext ha.1 ha.2
  have hword : List.ofFn f = (List.ofFn e).map (physicalT2ShiftEdge t) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hh)
  have hf (v : Fin (m + 1) → CoefficientRgEdge) :
      List.ofFn v = v 0 :: List.ofFn (v ∘ Fin.succ) := List.ofFn_succ
  change T.correctedSource (f 0 :: List.ofFn (f ∘ Fin.succ)) n a (fun i => x i + t) =
    T.correctedSource (e 0 :: List.ofFn (e ∘ Fin.succ)) n a x * _
  rw [← hf f, ← hf e, hword]
  exact hCov t (List.ofFn e) n a x

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
