-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerWindows
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorStages

/-! # Retained inner levels in the actual auxiliary sorting frame -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem orientedReferenceFace_true_iff (σ : Cube → Bool) (c : Cube) (j : Fin 3) :
    ((c, j), true) ∈ orientedReferenceFaces σ ↔ IsSurfacePlaquette σ c j := by
  change (σ c ≠ σ (c + TiltedIsing.unitVec j) ∧ σ c = true) ↔
    (σ c = true ∧ σ (c + TiltedIsing.unitVec j) = false)
  cases h : σ c <;> cases h' : σ (c + TiltedIsing.unitVec j) <;> simp

private theorem faceUnrot_true_mem_iff {i : Fin 3} (σ : Cube → Bool) (c : Cube) (j : Fin 3) :
    faceUnrot i ((c, j), true) ∈ orientedReferenceFaces σ ↔
      IsSurfacePlaquette (axisRotatedConfig i σ) c j := by
  change ((axisUnrotateCube i c, sosAxisUnrotateDirection i j), true) ∈
    orientedReferenceFaces σ ↔ _
  rw [orientedReferenceFace_true_iff]
  unfold IsSurfacePlaquette axisRotatedConfig
  rw [axisUnrotateCube_step]

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (d : CylHistoryInnerDefect X.history.lower)

include d in
private theorem auxiliaryHistory_inner_reference_graphs :
    IsGraphConfiguration (axisRotatedConfig 1 (auxiliaryReference S)) ∧
      IsGraphConfiguration (axisRotatedConfig 1 X.history.lower.intermediate) := by
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 := by
    intro hz
    have hd : d.val ∈ X.history.lower.innerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).2 hz, Finset.notMem_empty] at hd
  exact ⟨graphConfiguration_of_verticalAntitone _
      (hasFiberEnds_two_of_verticalEnds (hasVerticalEnds_rot (auxiliaryReference_hasFiberEnds S 1 hactive)))
      (antitoneIn_two_rot (auxiliaryReference_isMonotone S).2.1),
    graphConfiguration_of_verticalAntitone _
      (hasFiberEnds_two_of_verticalEnds (hasVerticalEnds_rot (X.innerStep.2 hactive).2.1))
      (antitoneIn_two_rot (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos))⟩

/-- In an actual inner defect's lifted slot, the positive wall faces retained
on the final reference occupy a single integer interval. Its two endpoints
are the intersections of the corresponding intermediate and final height
intervals. If an endpoint column is outside the defect collar the incidence
is empty (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_innerRetainedWall_levels (x : Square) (w : Fin 2) (z : ℤ) :
    let P := auxiliaryPeriodMap S
    let N := nbhd2 (cylAxisSupportLift P 1 d.val.support)
    let φ := axisRotatedConfig 1 (auxiliaryReference S)
    let H := axisRotatedConfig 1 X.history.lower.intermediate
    let y := verticalNeighbor x w
    faceUnrot 1 (((x.1, x.2, z), verticalWallNormal w), true) ∈
        cylHistoryInnerFootprint X.history.lower d ∩ orientedReferenceFaces (auxiliaryReference S) ↔
      x ∈ N ∧ y ∈ N ∧
        z ∈ Finset.Ico (max (TiltedIsing.columnHeight φ y) (TiltedIsing.columnHeight H y))
          (min (TiltedIsing.columnHeight φ x) (TiltedIsing.columnHeight H x)) := by
  intro P N φ H y
  obtain ⟨hgφ, hgH⟩ := auxiliaryHistory_inner_reference_graphs X d
  change faceUnrot 1 _ ∈ axisReferenceFootprint 1 X.history.lower.intermediate N ∩
    orientedReferenceFaces (auxiliaryReference S) ↔ _
  rw [Set.mem_inter_iff, ← mem_axisReferenceFootprint_rot_iff, faceUnrot_true_mem_iff]
  change (((((x.1, x.2, z), verticalWallNormal w), true) : OrientedReferenceFace) ∈
    orientedReferenceFaces H ∧ x ∈ N ∧
      axisPlanePoint 2 ((x.1, x.2, z) + TiltedIsing.unitVec (verticalWallNormal w)) ∈ N) ∧
    IsSurfacePlaquette φ (x.1, x.2, z) (verticalWallNormal w) ↔ _
  rw [orientedReferenceFace_true_iff, unitVec_verticalWallNormal,
    isSurfacePlaquette_wall_iff hgφ, isSurfacePlaquette_wall_iff hgH]
  simp only [axisPlanePoint_two, Finset.mem_Ico, max_le_iff, lt_min_iff]
  tauto

/-- A retained inner dot is simultaneously the transition of both sorting
graphs at that slot, so an incidence has at most one dot. -/
theorem auxiliaryHistory_innerRetainedDot_level (x : Square) (z : ℤ) :
    let P := auxiliaryPeriodMap S
    let N := nbhd2 (cylAxisSupportLift P 1 d.val.support)
    let φ := axisRotatedConfig 1 (auxiliaryReference S)
    let H := axisRotatedConfig 1 X.history.lower.intermediate
    faceUnrot 1 (((x.1, x.2, z), 2), true) ∈
        cylHistoryInnerFootprint X.history.lower d ∩ orientedReferenceFaces (auxiliaryReference S) ↔
      x ∈ N ∧ z = TiltedIsing.columnHeight φ x - 1 ∧ z = TiltedIsing.columnHeight H x - 1 := by
  intro P N φ H
  obtain ⟨hgφ, hgH⟩ := auxiliaryHistory_inner_reference_graphs X d
  change faceUnrot 1 _ ∈ axisReferenceFootprint 1 X.history.lower.intermediate N ∩
    orientedReferenceFaces (auxiliaryReference S) ↔ _
  rw [Set.mem_inter_iff, ← mem_axisReferenceFootprint_rot_iff, faceUnrot_true_mem_iff]
  change (((((x.1, x.2, z), 2), true) : OrientedReferenceFace) ∈ orientedReferenceFaces H ∧
    x ∈ N ∧ axisPlanePoint 2 ((x.1, x.2, z) + TiltedIsing.unitVec 2) ∈ N) ∧
    IsSurfacePlaquette φ (x.1, x.2, z) 2 ↔ _
  rw [orientedReferenceFace_true_iff, isSurfacePlaquette_dot_iff hgφ, isSurfacePlaquette_dot_iff hgH]
  have hv : axisPlanePoint 2 ((x.1, x.2, z) + TiltedIsing.unitVec 2) = x := by
    simp [axisPlanePoint_two, TiltedIsing.unitVec]
  rw [hv]
  tauto

/-- The retained portion of an actual inner incidence on the cylinder is read
on any chosen lift of its transverse slot. The same face on that lift is in
both references. This realizes the interval and singleton cover on the quotient
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_innerRetainedIncidence_eq (x : Square) (j : Fin 3)
    (q : CylOrientedFace (cylRot 1 (auxiliaryPeriodMap S))) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 1 P
    let Q := cylHistoryInnerFootprint X.history.lower d ∩
      orientedReferenceFaces (auxiliaryReference S)
    q ∈ cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' Q) ∧
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j) ↔
      ∃ z : ℤ, faceUnrot 1 (((x.1, x.2, z), j), true) ∈ Q ∧
        cylOrientedFace P' (((x.1, x.2, z), j), true) = q := by
  intro P P' Q
  have hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd := d.property
    change d.val ∈ X.history.lower.innerDefects at hd
    simp only [(auxiliaryHistory_inactiveDefects X).2 hz, Finset.notMem_empty] at hd
  have : (CylAxisPeriods P' 2).FiniteIndex := cylRotFiniteIndex_auxiliary S 1 hactive
  let D := (Set.toFinite (show Set (CylAxisSquareTorus P' 2) from d.val.support)).toFinset
  have hD : (D : Set (CylAxisSquareTorus P' 2)) = d.val.support := (Set.toFinite _).coe_toFinset
  have hI :
      cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' cylHistoryInnerFootprint X.history.lower d) =
        {q ∈ cylOrientedFace P' '' orientedReferenceFaces
          (axisRotatedConfig 1 X.history.lower.intermediate) |
          cylVerticalFaceIndex q ∈ cylVerticalCoverIndices D} := by
    rw [← cylVerticalFootprint_eq_indices, hD]
    exact cylAxisFootprint_rotated_orbits 1 _ _
  constructor
  · rintro ⟨⟨_, ⟨r, hr, rfl⟩, rfl⟩, hidx⟩
    have hmem : cylRotOrbitEquiv P 1 (cylOrientedFace P r) ∈
        cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' cylHistoryInnerFootprint X.history.lower d) :=
      ⟨_, ⟨r, hr.1, rfl⟩, rfl⟩
    rw [hI] at hmem
    obtain ⟨z, hz, he⟩ := cylVerticalFace_exists_at_slotRep
      (cylPeriodic_rot X.history.lower.intermediatePeriodic.1) hmem.1 x
      ((congrArg Prod.fst hidx).symm)
    rw [congrArg Prod.snd hidx] at hz he
    let b := (cylRotOrbitEquiv P 1 (cylOrientedFace P r)).2
    let f : OrientedReferenceFace := (((x.1, x.2, z), j), b)
    have hef : cylOrientedFace P (faceUnrot 1 f) = cylOrientedFace P r := by
      apply (cylRotOrbitEquiv P 1).injective
      rwa [cylRotOrbitEquiv_faceUnrot]
    have hφ : faceUnrot 1 f ∈ orientedReferenceFaces (auxiliaryReference S) :=
      (cylOrientedFace_mem_cylFaces_iff (auxiliaryReference_periodic S) _).mp
        (hef ▸ ⟨r, hr.2, rfl⟩)
    have hb : b = true :=
      (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) _ hφ).1
    have hf : faceUnrot 1 f ∈ cylHistoryInnerFootprint X.history.lower d := by
      have hi : cylVerticalFaceIndex (cylOrientedFace P' f) ∈ cylVerticalCoverIndices D :=
        he.symm ▸ hmem.2
      have hnear := (cylVerticalCoverIndex_mk_iff D f).mp hi
      apply (mem_axisReferenceFootprint_rot_iff _ _ f).mp
      rw [← hD]
      exact ⟨hz, hnear⟩
    exact ⟨z, by simpa only [f, hb] using (show faceUnrot 1 f ∈ Q from ⟨hf, hφ⟩),
      by simpa only [← hb] using he⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨_, ⟨_, hz, rfl⟩, cylRotOrbitEquiv_faceUnrot P _⟩, rfl⟩

/-- The wall slice of the retained inner footprint is the quotient image of the
intersection of the two intervals, with no choice of a face representative
in the definition of the slice. -/
theorem auxiliaryHistory_innerRetainedWall_quotient (x : Square) (w : Fin 2) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 1 P
    let N := nbhd2 (cylAxisSupportLift P 1 d.val.support)
    let φ := axisRotatedConfig 1 (auxiliaryReference S)
    let H := axisRotatedConfig 1 X.history.lower.intermediate
    let y := verticalNeighbor x w
    let J := Finset.Ico (max (TiltedIsing.columnHeight φ y) (TiltedIsing.columnHeight H y))
      (min (TiltedIsing.columnHeight φ x) (TiltedIsing.columnHeight H x))
    {q ∈ cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' (cylHistoryInnerFootprint X.history.lower d ∩
      orientedReferenceFaces (auxiliaryReference S))) |
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, verticalWallNormal w)} =
      (fun z : ℤ => cylOrientedFace P' (((x.1, x.2, z), verticalWallNormal w), true)) ''
        {z ∈ (J : Set ℤ) | x ∈ N ∧ y ∈ N} := by
  intro P P' N φ H y J
  ext q
  change (_ ∧ _) ↔ ∃ z : ℤ, (z ∈ J ∧ x ∈ N ∧ y ∈ N) ∧ _
  have h := auxiliaryHistory_innerRetainedIncidence_eq X d x (verticalWallNormal w) q
  dsimp only at h
  rw [h]
  apply exists_congr
  intro z
  have hz := auxiliaryHistory_innerRetainedWall_levels X d x w z
  dsimp only at hz
  rw [hz]
  change (x ∈ N ∧ y ∈ N ∧ z ∈ J) ∧ _ ↔ _
  tauto

/-- The dot slice of the retained inner footprint on the cylinder is a
singleton if the columns have the same height and the slot is in the
collar, and is empty otherwise. -/
theorem auxiliaryHistory_innerRetainedDot_quotient (x : Square) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 1 P
    let N := nbhd2 (cylAxisSupportLift P 1 d.val.support)
    let φ := axisRotatedConfig 1 (auxiliaryReference S)
    let H := axisRotatedConfig 1 X.history.lower.intermediate
    {q ∈ cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' (cylHistoryInnerFootprint X.history.lower d ∩
      orientedReferenceFaces (auxiliaryReference S))) |
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, 2)} =
      if x ∈ N ∧ TiltedIsing.columnHeight φ x = TiltedIsing.columnHeight H x then
        {cylOrientedFace P' (((x.1, x.2, TiltedIsing.columnHeight φ x - 1), 2), true)}
      else ∅ := by
  intro P P' N φ H
  ext q
  have h := auxiliaryHistory_innerRetainedIncidence_eq X d x 2 q
  dsimp only at h
  rw [Set.mem_ofPred_eq, h]
  have hz (z : ℤ) := auxiliaryHistory_innerRetainedDot_level X d x z
  dsimp only at hz
  simp only [hz]
  split_ifs with hx
  · constructor
    · rintro ⟨z, ⟨_, rfl, _⟩, rfl⟩
      exact Set.mem_singleton _
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      exact ⟨_, ⟨hx.1, rfl, congrArg (· - 1) hx.2⟩, hq.symm⟩
  · constructor
    · rintro ⟨z, ⟨hz, hφ, hH⟩, _⟩
      change z = TiltedIsing.columnHeight φ x - 1 at hφ
      change z = TiltedIsing.columnHeight H x - 1 at hH
      exact (hx ⟨hz, by omega⟩).elim
    · simp

end
end TiltedIsing.Impl.Interface
