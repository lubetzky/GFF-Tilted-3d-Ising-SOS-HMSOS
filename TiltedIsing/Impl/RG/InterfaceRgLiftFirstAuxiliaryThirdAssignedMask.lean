-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerOrbitMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWallMask
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerAnchors
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Interface.InterfaceLiftFirstConnectivity

/-! # The third-stage assignment on the original matching reference -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "R" => auxiliaryReference S
local notation "H" => X.history.lower.finalSurface

/-- The same diagonal lift that contains the sorting mask on the final lower
graph contains the third-stage assignment on the matching reference.
If the two sorting dots differ, the lower changed vertical interval joins them. -/
theorem auxiliaryLiftFirst_thirdAssignedMask_anchored
    (P : TorusPartialMatching L) (root : P.liftSupport)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (h₃ : AuxiliarySectorVerticalActive S)
    (d : ↥X.history.verticalDefects) (r : Square)
    (hr : r ∈ cylAxisSupportLift G 2 d.val.support)
    (hfaces : ∀ f ∈ cylLiftFirstComponentFaces G 2 H d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) :
    ∀ f ∈ cylLiftFirstComponentFaces G 2 R d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let Q (σ : Cube → Bool) := cylLiftFirstComponentFaces G 2 σ d.val.support r
  let V := nbhd2 (cylLiftedSupportComponent G 2 d.val.support r)
  let a := fun z => charge (axisDefectSupport.axisFiber 2 H z)
  let b := fun z => charge (axisDefectSupport.axisFiber 2 R z)
  have hH : AxisHeightGraph 2 H a := axisHeightGraph_of_antitone 2 H X.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
  have hR : AxisHeightGraph 2 R b := axisHeightGraph_of_antitone 2 R
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2)
    (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S h₃))
  have hrV : r ∈ V := mem_nbhd2_of_sqStarDist_le ⟨hr, .refl⟩ (by simp [sqStarDist_eq_supDist])
  let f := axisColumnDot 2 r (a r)
  have hf : f ∈ Q H := axisColumnDot_mem 2 H a hH V r hrV
  have allQ (g : OrientedReferenceFace) (hg : g ∈ Q R)
      (v : HexVertex) (hv : v ∈ projectedPlaquetteTriangles g.1) : v ∈ P.liftSupport :=
    hW (auxiliaryLiftFirst_assignedFace_in_window X (.inr d) g
      (Set.mem_iUnion₂.mpr ⟨r, hr, hg⟩) hg.1 hv)
  have connect (g : OrientedReferenceFace) (hg : g ∈ Q R)
      (hgW : ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftComponent root) :
      ∀ q ∈ Q R, ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ P.liftComponent root := by
    intro q hq
    have hconn := cylLiftFirstComponentFaces_connected G 2 R b hR d.val.support hr
    exact facePath_in_lift_of_supported P root allQ
      ⟨hg, hq, hconn.preconnected ⟨g, hg⟩ ⟨q, hq⟩⟩ hgW
  by_cases hcommon : f ∈ orientedReferenceFaces R
  · exact connect f ⟨hcommon, hf.2⟩ (hfaces f hf)
  · have hchange : H f.1.1 ≠ R f.1.1 ∨
        H (f.1.1 + TiltedIsing.unitVec 2) ≠ R (f.1.1 + TiltedIsing.unitVec 2) := by
      by_contra! he
      exact hcommon ((orientedReferenceFaces_mem_congr H R f he.1 he.2).mp hf.1)
    have full (c : Cube) (hc : H c ≠ R c) (j : Fin 6) : hexTri c j ∈ P.liftSupport :=
      hW (auxiliaryLiftFirst_stageChange_in_window X H (Or.inr (Or.inl rfl)) c hc
        (hexTri_mem_projection c j))
    have reaches (c : Cube) (hc : squareOfCube c = r) (hd : H c ≠ R c)
        (hmeet : MeetsW (P.liftComponent root) c) :
        ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot 2 r (b r)).1, v ∈ P.liftComponent root := by
      have hcube := hexTri_all_mem_of_one
        (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj) c (full c hd) hmeet.choose_spec
      obtain ⟨x, hx, _, _, hpos⟩ := verticalDot_anchored P root hH hR full hcube hd
      rw [hc] at hpos
      let g := axisColumnDot 2 r (b r)
      have hstep : g.1.1 + TiltedIsing.unitVec 2 = axisColumnCube 2 r (b r) := by
        change axisColumnCube 2 r (b r - 1) + TiltedIsing.unitVec 2 = _
        rw [← axisColumnCube_succ]
        congr 1
        omega
      intro v hv
      rcases hpos with hpos | hpos
      · obtain ⟨j, hj⟩ := face_mem_hexTri g.1.1 2 v hv
        rw [hj, ← show x = g.1.1 from hpos]
        exact hx j
      · obtain ⟨j, hj⟩ := face_mem_hexTri_succ g.1.1 2 v hv
        rw [hj, hstep, ← hpos]
        exact hx j
    apply connect (axisColumnDot 2 r (b r)) (axisColumnDot_mem 2 R b hR V r hrV)
    let v := (plaquetteEdge f.1.1 f.1.2).1
    have hv : v ∈ projectedPlaquetteTriangles f.1 := (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)
    have hvW := hfaces f hf v hv
    rcases hchange with hd | hd
    · obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 2 v hv
      exact reaches f.1.1 (by cases r; rfl) hd ⟨j, hj ▸ hvW⟩
    · obtain ⟨j, hj⟩ := face_mem_hexTri_succ f.1.1 2 v hv
      refine reaches (f.1.1 + TiltedIsing.unitVec 2) ?_ hd ⟨j, hj ▸ hvW⟩
      change axisPlanePoint 2 (f.1.1 + TiltedIsing.unitVec 2) = r
      rw [interfaceAxisPlanePoint_add, show axisPlanePoint 2 (TiltedIsing.unitVec 2) = 0 from rfl,
        add_zero]
      cases r
      rfl

end TiltedIsing.Impl.RG
