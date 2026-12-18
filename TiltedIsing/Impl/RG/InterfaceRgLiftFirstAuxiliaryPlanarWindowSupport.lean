-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedInputsChange

/-! # The planar expanded window covers all changed cubes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem planarTilingClosure_covers (φ : PlanarFootprintReference) (U : Set HexVertex) :
    U ⊆ projectedFootprintTriangleSupport (interfaceReferenceTilingClosure φ.spin U) := by
  intro v hv
  have perfect := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  obtain ⟨e, ⟨⟨q, rfl⟩, hq⟩, _⟩ := perfect.2 v
  have hor : (q.1, true) ∈ orientedReferenceFaces φ.spin := by
    refine ⟨?_, q.property.1⟩
    change φ.spin q.1.1 ≠ φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2)
    rw [q.property.1, q.property.2]
    decide
  have ht : v ∈ projectedPlaquetteTriangles q.1 := by
    simpa [projectedPlaquetteTriangles, surfacePlaquetteEdge] using hq
  exact ⟨(q.1, true), ⟨hor, v, ht, hv⟩, by simpa [projectedPlaquetteTriangles] using ht⟩

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Every changed cube of the actual planar history is covered by the
-- expanded window, including lower changes canceled at a later stage.
theorem auxiliaryLiftFirst_planarHistory_changes_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    (c : Cube)
    (hc : H.lower.intermediate.val c ≠ φ.spin c ∨
      H.lower.finalState.val c ≠ φ.spin c ∨ H.interface.val c ≠ φ.spin c) :
    IsWCube W c := by
  have owner : ∃ a : AuxiliaryLiftFirstPlanarOwner H, auxiliaryLiftFirstPlanarOwnerChange H a c := by
    by_cases hT : H.lower.intermediate.val c = φ.spin c
    · by_cases hF : H.lower.finalState.val c = H.lower.intermediate.val c
      · have hI : H.interface.val c ≠ H.lower.finalState.val c := by
          intro he
          exact hc.elim (fun h => h hT) (fun h => h.elim (fun h => h (hF.trans hT))
            (fun h => h (he.trans (hF.trans hT))))
        have hit : ∃ d ∈ H.vertical, axisPlanePoint 2 c ∈
            axisDefectSupport 2 d.val.val H.lower.finalState.val := by
          by_contra! h
          exact hI (H.patch.2 c h)
        obtain ⟨d, hd, hz⟩ := hit
        exact ⟨.inr ⟨d, hd⟩, (H.patch.1 d hd c hz).symm.trans_ne hI⟩
      · have hit : ∃ d ∈ H.lower.innerDefects, axisPlanePoint 1 c ∈
            axisDefectSupport 1 d.val.val H.lower.intermediate.val := by
          by_contra! h
          exact hF (H.lower.innerPatch.2 c h)
        obtain ⟨d, hd, hz⟩ := hit
        exact ⟨.inl (.inr ⟨d, hd⟩), (H.lower.innerPatch.1 d hd c hz).symm.trans_ne hF⟩
    · have hit : ∃ d ∈ H.lower.outerDefects, axisPlanePoint 0 c ∈
          axisDefectSupport 0 d.val.val φ.spin := by
        by_contra! h
        exact hT (H.lower.outerPatch.2 c h)
      obtain ⟨d, hd, hz⟩ := hit
      exact ⟨.inl (.inl ⟨d, hd⟩), (H.lower.outerPatch.1 d hd c hz).symm.trans_ne hT⟩
  obtain ⟨a, ha⟩ := owner
  let C := auxiliaryLiftFirstPlanarOwnerBaseComponent H a
  intro j
  apply hW C
  apply planarTilingClosure_covers φ
  exact Or.inr ⟨c, ⟨a, rfl, ha⟩, projectedPlaquetteTriangles_subset_cubeProjection_left (c, hexLineDir j 0) (hexTri_line c j).1⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Every planar history whose expanded masks are contained in the sheet
-- has an actual cylindrical history, with all three periodized states.
theorem auxiliaryLiftFirst_planarHistory_has_periodization_of_expanded {S : InterfaceMatchingSector}
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root) :
    let per := auxiliaryLiftFirstPeriodizeStage (auxiliaryPeriodMap S) (auxiliaryReference S) φ.spin
    ∃ X : AuxiliaryInterfaceHistory S,
      X.history.lower.intermediate = per H.lower.intermediate ∧
      X.history.lower.finalSurface = per H.lower.finalState ∧
      X.history.interface = per ⟨H.interface.val, H.interface_relative_finite⟩ :=
  auxiliaryLiftFirst_planarHistory_has_periodization h₃ P hP hM root ht H hφ
    (auxiliaryLiftFirst_planarHistory_changes_in_expanded H hW) hW

end
end TiltedIsing.Impl.RG
