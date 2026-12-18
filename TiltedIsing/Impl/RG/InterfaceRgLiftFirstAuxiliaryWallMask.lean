-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySpinCopy
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryAnchoring
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.Interface.GraphSurfaceFootprint

/-! # Wall readout on a copied lifted collar

See the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]. The target wall mask is read from the actual
target spins on the copied columns of one lifted collar.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Copied antitone columns determine the complete mask on a translated neighborhood. -/
theorem liftFirstShiftedMask_eq_of_anchoredColumnDots {W : Set HexVertex} (i : Fin 3)
    (σ τ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (ht : AntitoneIn i τ) (t : Cube) (N : Set Square)
    (hcopy : ∀ x, MeetsW W x → τ (x + t) = σ x)
    (hfaces : ∀ f ∈ axisReferenceFootprint i σ N, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
    orientedFaceShift t '' axisReferenceFootprint i σ N =
      axisReferenceFootprint i τ {z | z - axisPlanePoint i t ∈ N} := by
  have columns (c : Cube) (hc : axisPlanePoint i c ∈ N) : τ (c + t) = σ c := by
    have hd := axisColumnDot_mem i σ h hg N (axisPlanePoint i c) hc
    simpa only [axisColumnCube_eta] using anchoredColumn_eq i (axisPlanePoint i c) hg ht hcopy
      (hfaces _ hd) (cubeCoord c i)
  have readout (q : OrientedReferenceFace) :
      orientedFaceShift t q ∈ axisReferenceFootprint i τ {z | z - axisPlanePoint i t ∈ N} ↔
        q ∈ axisReferenceFootprint i σ N := by
    obtain ⟨⟨c, j⟩, o⟩ := q
    have hstep : c + t + TiltedIsing.unitVec j = c + TiltedIsing.unitVec j + t := by abel
    change ((τ (c + t) ≠ τ (c + t + TiltedIsing.unitVec j) ∧ τ (c + t) = o) ∧
      axisPlanePoint i (c + t) - axisPlanePoint i t ∈ N ∧
      axisPlanePoint i (c + t + TiltedIsing.unitVec j) - axisPlanePoint i t ∈ N) ↔ _
    rw [hstep, interfaceAxisPlanePoint_add, interfaceAxisPlanePoint_add,
      add_sub_cancel_right, add_sub_cancel_right]
    change (_ ∧ _ ∧ _) ↔ ((σ c ≠ σ (c + TiltedIsing.unitVec j) ∧ σ c = o) ∧ _ ∧ _)
    constructor
    · rintro ⟨hs, hc, hd⟩
      exact ⟨by simpa only [columns c hc, columns _ hd] using hs, hc, hd⟩
    · rintro ⟨hs, hc, hd⟩
      exact ⟨by simpa only [columns c hc, columns _ hd], hc, hd⟩
  ext q
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (readout f).mpr hf
  · intro hq
    obtain ⟨f, rfl⟩ := (orientedFaceShift t).surjective q
    exact ⟨f, (readout f).mp hq, rfl⟩

/-- Read all actual sorted-graph faces of one third-stage component on the
copied graph, including both endpoint dots and every intervening wall. The
neighborhood in the target is that single translated source collar. -/
theorem auxiliaryLiftFirst_thirdCopy_shiftedWallMask
    {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport)
    (τ : Cube → Bool) (ht : AntitoneIn 2 τ) (t : Cube)
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → τ (x + t) = X.history.lower.finalSurface x)
    (d : ↥X.history.verticalDefects) (a : Square)
    (hfaces : ∀ f ∈ cylLiftFirstComponentFaces (auxiliaryPeriodMap S) 2
        X.history.lower.finalSurface d.val.support a,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) :
    orientedFaceShift t '' cylLiftFirstComponentFaces (auxiliaryPeriodMap S) 2
        X.history.lower.finalSurface d.val.support a =
      axisReferenceFootprint 2 τ
        (nbhd2 {z | z - axisPlanePoint 2 t ∈
          cylLiftedSupportComponent (auxiliaryPeriodMap S) 2 d.val.support a}) := by
  have hg := axisHeightGraph_of_antitone 2 X.history.lower.finalSurface X.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
  rw [nbhd2_translate]
  exact liftFirstShiftedMask_eq_of_anchoredColumnDots 2 _ τ _ hg ht t _ hcopy hfaces

end TiltedIsing.Impl.RG
