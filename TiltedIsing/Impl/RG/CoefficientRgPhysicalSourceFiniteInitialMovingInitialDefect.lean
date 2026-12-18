-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRawChart
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCenteredReadout

/-! # The physical initial derivative in the raw remainder chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- The rooted raw coordinate is exactly the weighted difference
between the derivative of the first-step source field and the
centered raw lift of a specified bare coefficient
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_sourceRootedRawCoordinate_eq_initialDefect_of_markedNorm
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (bare : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (a c : {x : ℝ // 0 < x}) (ρA : NNReal) (hρA : 0 < ρA)
    (hw : firstBulkSourceMarkedNorm w a c ρA < ⊤)
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) :
    let e := E.toFirstSourceEdge
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    torusFirstTrees_sourceRootedRawCoordinate E (fun S => w S (Finsupp.single e 1) - bare S) p κ ρ s i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        (deriv (fun t => coefficientRgFirstStepCenteredSourceField w p e t (2*i.1+2) i.2.1 i.2.2) 0 -
          coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare p) (2*i.1+2) i.2.1
            (fun j => i.2.2 j + u)) := by
  intro e u
  have hu : -(firstTreePlanarOccurrence E.val.1).2 = u := by
    have h := congrArg Prod.fst E.toFirstSourceEdge_projects
    have h0 : blackVertex e.1 = E.val.1 := h
    change -(firstTreePlanarOccurrence E.val.1).2 =
      -(firstTreePlanarOccurrence (blackVertex e.1)).2
    rw [h0]
  unfold torusFirstTrees_sourceRootedRawCoordinate
  rw [hu, coefficientRgFirstStepCenteredSourceField_deriv_zero_eq_of_markedNorm w a c ρA hρA hw]
  congr 1
  by_cases h : 2 ≤ 2*i.1+2 ∧ ∀ j, (i.2.1 j).2 = JetMultiIndex.zero
  · simp only [coefficientRgZeroJetRaw, ite_eq_left h, coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport]
    ring
  · simp only [coefficientRgZeroJetRaw, ite_eq_right h, sub_zero]

/-- The local bilinear at the marked origin is already killed by the
initial raw remainder weight. Its coefficient can be subtracted
before or after entering the weighted chart
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawAnchoredRemainderWeight_centeredContact_eq_zero
    (κ ρ s : ℝ) (α : Fin 2 → Fin 4) :
    sourceRGRawAnchoredRemainderWeight 0 κ ρ s
      (⟨0, (fun j => (α j, JetMultiIndex.zero)), fun _ => 0⟩ : SourceRGRawSourceIndex) = 0 := by
  simp [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight, jetWordOrder,
    JetMultiIndex.order, JetMultiIndex.zero, rgIntegerDisplacement]

end TiltedIsing.Impl.RG
