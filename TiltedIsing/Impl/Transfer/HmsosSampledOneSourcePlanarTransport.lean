-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformInitialDegreeDefect
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
import Mathlib.Tactic

/-! # The single-edge ultraviolet defect on auxiliary tori -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The single-edge rooted defect depends on the planar coefficient and
the signed first step. Its estimate may use an auxiliary cofinal family
with the same planar coefficients as the prescribed family
(the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledOneSourceRootedDefect_eq_of_planarCoefficient_eq
    [LinearOrder FieldOccurrence] {Ξ Ξ' : Type} [TopologicalSpace Ξ] [TopologicalSpace Ξ']
    {A : RGAdmissible Ξ} {A' : RGAdmissible Ξ'} {β : ℝ}
    {hβ : β ∈ A.betaRange} {hβ' : β ∈ A'.betaRange}
    {ξ : Ξ} {ξ' : Ξ'} {hξ : ξ ∈ A.parameterRange} {hξ' : ξ' ∈ A'.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (Q' : RGCoefficientSplitCertificate A' β hβ' ξ' hξ')
    (hPlanar : ∀ P, A.planarCoefficient β ξ P = A'.planarCoefficient β ξ' P)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (e : TorusFirstTreesPlanarSourceEdge) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hs : MovingFirstStepSourceDoubleSummable Q K L M sites q r {e.toFirstSourceEdge})
    (hs' : MovingFirstStepSourceDoubleSummable Q' K L M sites q r' {e.toFirstSourceEdge}) :
    (fun S => movingFirstStepBulkKernel Q K L M sites q S (Finsupp.single e.toFirstSourceEdge 1) -
        movingFirstStepBareSingleEdge A β ξ K q L M sites e S) =
      (fun S => movingFirstStepBulkKernel Q' K L M sites q S (Finsupp.single e.toFirstSourceEdge 1) -
        movingFirstStepBareSingleEdge A' β ξ' K q L M sites e S) := by
  classical
  have hTerm {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2 * d)))
      (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :
      torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 e site U i =
        torusFirstTreesMovingMarkedPlanarTerm A' β ξ' K q L M 1 e site U i := by
    have h v : (i.2 v).bareCoefficient A β ξ = (i.2 v).bareCoefficient A' β ξ' := by
      cases i.2 v <;> simp [TorusFirstTreesPlanarInput.bareCoefficient, hPlanar]
    unfold torusFirstTreesMovingMarkedPlanarTerm
    simp_rw [h]
  funext S
  by_cases hS : FirstTreePhysicalSupport S
  · rw [movingFirstStepBulkKernel_singleEdge_eq_planarMarkedSum_of_doubleSummable Q K q L M sites
      e r hr hs S hS, movingFirstStepBulkKernel_singleEdge_eq_planarMarkedSum_of_doubleSummable
      Q' K q L M sites e r' hr' hs' S hS]
    simp only [movingFirstStepBareSingleEdge, ite_eq_left hS]
    simp_rw [hTerm]
  · have hm : (Finsupp.single e.toFirstSourceEdge 1 : CoefficientRgFirstStepPlanarMultiIndex) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    simp only [movingFirstStepBulkKernel, ite_eq_right hm, ite_eq_right hS, movingFirstStepBareSingleEdge]

end TiltedIsing.Impl.RG
