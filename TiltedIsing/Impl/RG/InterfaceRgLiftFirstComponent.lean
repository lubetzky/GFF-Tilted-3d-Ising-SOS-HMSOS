-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstConnectivity
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerAnchors
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Diagonal anchoring of one lifted interface collar

This module replaces the footprint transport inference in the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].
The path argument here anchors the whole lifted collar before any
translation to the destination period map.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris

/-- If the faces selected by one lifted collar project into the pattern, they
all project into a single diagonal component. The reference is the graph
on which the footprint is formed, and may be the intermediate surface. -/
theorem cylLiftFirstComponentFaces_diagonalComponent
    {Λ : Type} [AddCommGroup Λ] (G : Λ →+ Cube) (i : Fin 3)
    (σ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (D : Set (CylAxisSquareTorus G i)) {a : Square} (ha : a ∈ cylAxisSupportLift G i D)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L)
    (supported : ∀ f ∈ cylLiftFirstComponentFaces G i σ D a,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport) :
    ∃ root : P.liftSupport, ∀ f ∈ cylLiftFirstComponentFaces G i σ D a,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let Q := cylLiftFirstComponentFaces G i σ D a
  let f := axisColumnDot i a (h a)
  have ha' : a ∈ nbhd2 (cylLiftedSupportComponent G i D a) :=
    mem_nbhd2_of_sqStarDist_le ⟨ha, .refl⟩ (by simp [sqStarDist_eq_supDist])
  have hf : f ∈ Q := axisColumnDot_mem i σ h hg _ a ha'
  have hc := cylLiftFirstComponentFaces_connected G i σ h hg D ha
  let u := (plaquetteEdge f.1.1 f.1.2).1
  have hu : u ∈ projectedPlaquetteTriangles f.1 := by
    rw [mem_projectedPlaquetteTriangles_iff]
    exact Or.inl rfl
  let root : P.liftSupport := ⟨u, supported f hf u hu⟩
  have hroot : u ∈ P.liftComponent root :=
    ⟨root.property, .refl root⟩
  have hfroot := projectedFace_in_lift_of_one P root f.1 (supported f hf) hu hroot
  refine ⟨root, fun g hg' => ?_⟩
  exact facePath_in_lift_of_supported P root supported
    ⟨hf, hg', hc.preconnected _ _⟩ hfroot

private theorem changedCube_in_collar_lift
    {Λ : Type} [AddCommGroup Λ] (G : Λ →+ Cube) (i : Fin 3)
    (σ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (D : Set (CylAxisSquareTorus G i)) (a : Square)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport)
    (hroot : ∀ f ∈ cylLiftFirstComponentFaces G i σ D a,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root)
    (c : Cube) (hc : axisPlanePoint i c ∈ cylLiftedSupportComponent G i D a)
    (support : ∀ j, hexTri c j ∈ P.liftSupport)
    (hlocal : ∀ r : P.liftSupport, IsWCube (P.liftComponent r) c →
      ∀ f ∈ axisReferenceFootprint i σ (nbhd2 {axisPlanePoint i c}),
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent r) :
    IsWCube (P.liftComponent root) c := by
  let croot : P.liftSupport := ⟨hexTri c 0, support 0⟩
  have hcRoot : IsWCube (P.liftComponent croot) c :=
    hexTri_all_mem_of_one (fun _ _ hv hu hadj => liftComponent_closed P croot hv hu hadj)
      c support ⟨support 0, .refl _⟩
  let z := axisPlanePoint i c
  let f := axisColumnDot i z (h z)
  have hd : sqStarDist z z ≤ 2 := by simp [sqStarDist_eq_supDist]
  have hf : f ∈ cylLiftFirstComponentFaces G i σ D a :=
    axisColumnDot_mem i σ h hg _ z (mem_nbhd2_of_sqStarDist_le hc hd)
  have hf' : f ∈ axisReferenceFootprint i σ (nbhd2 {z}) :=
    axisColumnDot_mem i σ h hg _ z (mem_nbhd2_of_sqStarDist_le (a := z) rfl hd)
  let v := (plaquetteEdge f.1.1 f.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles f.1 :=
    (mem_projectedPlaquetteTriangles_iff f.1 v).mpr (Or.inl rfl)
  obtain ⟨_, hvR⟩ := hroot f hf v hv
  obtain ⟨_, hvC⟩ := hlocal croot hcRoot f hf' v hv
  intro j
  obtain ⟨hjS, hjC⟩ := hcRoot j
  exact ⟨hjS, hvR.trans (hvC.symm.trans hjC)⟩

section ActualBlocks

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- In an actual auxiliary block, the selected intermediate faces and the
inner changes on that lifted support component lie in one diagonal component
of the pattern containing the block window. -/
theorem auxiliaryNormalizedBlock_innerLiftFirstFaces_diagonalComponent
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hWin : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (d : CylHistoryInnerDefect B.val.history.lower) {a : Square}
    (ha : a ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 1 d.val.support) :
    ∃ root : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces (auxiliaryPeriodMap S₀) 1
          B.val.history.lower.intermediate d.val.support a,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c : Cube, axisPlanePoint 1 c ∈
          cylLiftedSupportComponent (auxiliaryPeriodMap S₀) 1 d.val.support a →
        B.val.history.lower.finalSurface c ≠ B.val.history.lower.intermediate c →
        IsWCube (P.liftComponent root) c) := by
  let H := B.val.history.lower
  let G := auxiliaryPeriodMap S₀
  let K := cylLiftedSupportComponent G 1 d.val.support a
  let h (z : Square) := charge (axisDefectSupport.axisFiber 1 H.intermediate z)
  have h₁ : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 := by
    intro he
    exact (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects B.val).2 he)
  have hg : AxisHeightGraph 1 H.intermediate h := axisHeightGraph_of_antitone 1 H.intermediate
    (antitoneIn1_of_hmsosSurface H.intermediateHmsos) (B.val.innerStep.2 h₁).2.1
  have hsub : nbhd2 K ⊆ nbhd2 (cylAxisSupportLift G 1 d.val.support) :=
    nbhd2_mono_of_subset fun _ hx => hx.1
  obtain ⟨root, hroot⟩ := cylLiftFirstComponentFaces_diagonalComponent G 1 _ _ hg _ ha P
    (fun f hf v hv => hWin (auxiliaryNormalizedBlock_innerOwnerFace_in_window U s B d f
        ⟨hf.1, hsub hf.2.1, hsub hf.2.2⟩ hv))
  refine ⟨root, hroot, ?_⟩
  intro c hc hchange
  have support (j : Fin 6) : hexTri c j ∈ P.liftSupport := by
    apply hWin
    by_cases ht : H.intermediate c = auxiliaryReference S₀ c
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.finalSurface
        (Or.inr (Or.inl rfl)) c (fun he => hchange (he.trans ht.symm)) (hexTri_mem_projection c j)
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.intermediate
        (Or.inl rfl) c ht (hexTri_mem_projection c j)
  exact changedCube_in_collar_lift G 1 _ _ hg _ _ P root hroot c hc support
    (fun r hr => auxiliaryNormalizedBlock_innerCollar_in_lift U s B P r hWin hr hchange)

/-- The outer stage's selected reference faces and changes on one lifted
support component project into one diagonal component of the block window. -/
theorem auxiliaryNormalizedBlock_outerLiftFirstFaces_diagonalComponent
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hWin : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support) (h₃ : AuxiliarySectorVerticalActive S₀)
    (d : CylHistoryOuterDefect B.val.history.lower) {a : Square}
    (ha : a ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.val.support) :
    ∃ root : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces (auxiliaryPeriodMap S₀) 0
          (auxiliaryReference S₀) d.val.support a,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c : Cube, axisPlanePoint 0 c ∈
          cylLiftedSupportComponent (auxiliaryPeriodMap S₀) 0 d.val.support a →
        B.val.history.lower.intermediate c ≠ auxiliaryReference S₀ c →
        IsWCube (P.liftComponent root) c) := by
  let G := auxiliaryPeriodMap S₀
  let σ := auxiliaryReference S₀
  let K := cylLiftedSupportComponent G 0 d.val.support a
  have h₀ : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 := by
    intro he
    exact (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects B.val).1 he)
  have hg := axisHeightGraph_of_antitone 0 σ (auxiliaryReference_isMonotone S₀).1
    (auxiliaryReference_hasFiberEnds S₀ 0 h₀)
  have hsub : nbhd2 K ⊆ nbhd2 (cylAxisSupportLift G 0 d.val.support) :=
    nbhd2_mono_of_subset fun _ hx => hx.1
  obtain ⟨root, hroot⟩ := cylLiftFirstComponentFaces_diagonalComponent G 0 _ _ hg _ ha P
    (fun f hf v hv => hWin (auxiliaryNormalizedBlock_lowerAssignedFace_in_window U s B (.inl d) f
        ⟨hf.1, hsub hf.2.1, hsub hf.2.2⟩ hf.1 hv))
  refine ⟨root, hroot, fun c hc hchange => ?_⟩
  exact changedCube_in_collar_lift G 0 _ _ hg _ _ P root hroot c hc
    (fun j => hWin (auxiliaryNormalizedBlock_stageChange_in_window U s B
      B.val.history.lower.intermediate (Or.inl rfl) c hchange (hexTri_mem_projection c j)))
    (fun r hr => auxiliaryNormalizedBlock_outerCollar_in_lift U s B P r hWin h₃ hr hchange)

/-- The third inverse step's selected faces on its actual sorted graph and
its changes on one lifted support component lie in one diagonal component. -/
theorem auxiliaryNormalizedBlock_thirdLiftFirstFaces_diagonalComponent
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hWin : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (d : ↥B.val.history.verticalDefects) {a : Square}
    (ha : a ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 2 d.val.support) :
    ∃ root : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces (auxiliaryPeriodMap S₀) 2
          B.val.history.lower.finalSurface d.val.support a,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c : Cube, axisPlanePoint 2 c ∈
          cylLiftedSupportComponent (auxiliaryPeriodMap S₀) 2 d.val.support a →
        B.val.history.interface c ≠ B.val.history.lower.finalSurface c →
        IsWCube (P.liftComponent root) c) := by
  let H := B.val.history
  let G := auxiliaryPeriodMap S₀
  let K := cylLiftedSupportComponent G 2 d.val.support a
  have hg := axisHeightGraph_of_antitone 2 H.lower.finalSurface H.lower.finalSos
    (hasFiberEndsTwo_iff.mpr H.lower.finalPeriodic.2)
  have hsub : nbhd2 K ⊆ nbhd2 (cylAxisSupportLift G 2 d.val.support) :=
    nbhd2_mono_of_subset fun _ hx => hx.1
  obtain ⟨root, hroot⟩ := cylLiftFirstComponentFaces_diagonalComponent G 2 _ _ hg _ ha P
    (fun f hf v hv => hWin (auxiliaryNormalizedBlock_verticalOwnerFace_in_window U s B d f.1
      hf.1.1 (hsub hf.2.1) (hsub hf.2.2) hv))
  refine ⟨root, hroot, fun c hc hchange => ?_⟩
  have support (j : Fin 6) : hexTri c j ∈ P.liftSupport := by
    apply hWin
    by_cases ht : H.lower.finalSurface c = auxiliaryReference S₀ c
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.interface
        (Or.inr (Or.inr rfl)) c (fun he => hchange (he.trans ht.symm)) (hexTri_mem_projection c j)
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.lower.finalSurface
        (Or.inr (Or.inl rfl)) c ht (hexTri_mem_projection c j)
  exact changedCube_in_collar_lift G 2 _ _ hg _ _ P root hroot c hc support
    (fun r hr => auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P r hWin hr hchange)

end ActualBlocks

end TiltedIsing.Impl.RG
