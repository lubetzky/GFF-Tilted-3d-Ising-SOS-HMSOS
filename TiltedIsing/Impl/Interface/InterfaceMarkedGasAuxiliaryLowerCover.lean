-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryThirdCover
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRotation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorStages
import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisStage
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Transverse cover incidences of the two lower auxiliary stages -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

theorem cylAxisFootprint_rotated_orbits (i : Fin 3) (σ : Cube → Bool) (N : Set Square) :
    cylRotOrbitEquiv P i '' (cylOrientedFace P '' axisReferenceFootprint i σ N) =
      cylOrientedFace (cylRot i P) '' axisReferenceFootprint 2 (axisRotatedConfig i σ) N := by
  ext q
  constructor
  · rintro ⟨_, ⟨⟨⟨c, j⟩, b⟩, h, rfl⟩, rfl⟩
    let f : OrientedReferenceFace := ((axisRotateCube i c, axisRotateDirection i j), b)
    have hf : faceUnrot i f = ((c, j), b) := by
      simp [faceUnrot, f, axisUnrotateCube_axisRotateCube, axisUnrotateDirection_rotate]
    refine ⟨f, (mem_axisReferenceFootprint_rot_iff σ N f).mpr (hf.symm ▸ h), ?_⟩
    rw [← hf, cylRotOrbitEquiv_faceUnrot]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨faceUnrot i q, (mem_axisReferenceFootprint_rot_iff σ N q).mp hq, rfl⟩,
      cylRotOrbitEquiv_faceUnrot P q⟩

private theorem cylAxisFootprint_rotated_indices {i : Fin 3} {σ : Cube → Bool}
    (d : CylAxisDefect P i σ) (hfin : CylFiniteIndex (cylRot i P)) :
    ∃ I : Finset (CylAxisSquareTorus (cylRot i P) 2 × Fin 3),
      I.card ≤ 75 * d.support.ncard ∧
      cylRotOrbitEquiv P i '' (cylOrientedFace P '' axisReferenceFootprint i σ
        (nbhd2 (cylAxisSupportLift P i d.support))) =
        {q ∈ cylOrientedFace (cylRot i P) '' orientedReferenceFaces (axisRotatedConfig i σ) |
          cylVerticalFaceIndex q ∈ I} := by
  let P' := cylRot i P
  have : (CylAxisPeriods P' 2).FiniteIndex := hfin
  let D := (Set.toFinite (show Set (CylAxisSquareTorus P' 2) from d.support)).toFinset
  have hD : (D : Set (CylAxisSquareTorus P' 2)) = d.support := (Set.toFinite _).coe_toFinset
  refine ⟨cylVerticalCoverIndices D, ?_, ?_⟩
  · have hc : D.card = d.support.ncard :=
      (Set.ncard_eq_toFinset_card _ (Set.toFinite
        (show Set (CylAxisSquareTorus P' 2) from d.support))).symm
    exact (cylVerticalCoverIndices_card_le D).trans_eq (congrArg (75 * ·) hc)
  · rw [cylAxisFootprint_rotated_orbits, ← cylVerticalFootprint_eq_indices, hD]
    rfl

/-- The actual outer assigned footprint is covered by at most 75 candidate
incidences per support slot, in the outer sorting frame. An inactive outer
stage has no defect to index (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_outerFootprint_indices {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryOuterDefect X.history.lower) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 0 P
    let σ := auxiliaryReference S
    ∃ I : Finset (CylAxisSquareTorus P' 2 × Fin 3),
      I.card ≤ 75 * d.val.support.ncard ∧
      cylRotOrbitEquiv P 0 '' (cylOrientedFace P ''
        cylHistoryAssignedFootprint X.history.lower (Sum.inl d)) =
        {q ∈ cylOrientedFace P' '' orientedReferenceFaces (axisRotatedConfig 0 σ) |
          cylVerticalFaceIndex q ∈ I} := by
  have hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd : d.val ∈ X.history.lower.outerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).1 hz, Finset.notMem_empty] at hd
  exact cylAxisFootprint_rotated_indices d.val (cylRotFiniteIndex_auxiliary S 0 hactive)

/-- The actual inner footprint on the intermediate reference has the same
incidence bound in its sorting frame, prior to taking its carriers on the
final reference. An inactive inner stage has no defect to index. -/
theorem auxiliaryHistory_innerFootprint_indices {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryInnerDefect X.history.lower) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 1 P
    let σ := X.history.lower.intermediate
    ∃ I : Finset (CylAxisSquareTorus P' 2 × Fin 3),
      I.card ≤ 75 * d.val.support.ncard ∧
      cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' cylHistoryInnerFootprint X.history.lower d) =
        {q ∈ cylOrientedFace P' '' orientedReferenceFaces (axisRotatedConfig 1 σ) |
          cylVerticalFaceIndex q ∈ I} := by
  have hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd : d.val ∈ X.history.lower.innerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).2 hz, Finset.notMem_empty] at hd
  exact cylAxisFootprint_rotated_indices d.val (cylRotFiniteIndex_auxiliary S 1 hactive)

/-- The carried inner footprint consists of its surviving faces and the
whole outer footprints of defects whose added faces meet the inner footprint.
The contact is tested on the common lift before reading cylinder orbits. -/
theorem auxiliaryHistory_innerAssignedFootprint_eq {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryInnerDefect X.history.lower) :
    let h := X.history.lower
    let Q := cylHistoryInnerFootprint h d
    cylHistoryAssignedFootprint h (Sum.inr d) =
      (Q ∩ orientedReferenceFaces (auxiliaryReference S)) ∪
        ⋃ a : CylHistoryOuterDefect h,
          ⋃ _ : (Q ∩ cylAxisDefectAddedFaces a.val).Nonempty, cylHistoryOuterFootprint h a := by
  intro h Q
  change cylHistoryCarriedFootprint h d = _
  ext r
  constructor
  · intro hr
    obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr
    rcases hrq with ⟨rfl, _, hφ⟩ | ⟨a, hqa, hra⟩
    · exact Or.inl ⟨hq, hφ⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ⟨q, hq, hqa⟩, hra⟩)
  · rintro (⟨hrQ, hrφ⟩ | hr)
    · exact Set.mem_iUnion₂.mpr ⟨r, hrQ, Or.inl ⟨rfl, hrQ.1, hrφ⟩⟩
    · obtain ⟨a, ⟨q, hq, hqa⟩, hra⟩ := Set.mem_iUnion₂.mp hr
      exact Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨a, hqa, hra⟩⟩

/-- The actual outer-stage incidences are dots and complete rows on the
monotone matching reference in the outer sorting frame. -/
theorem auxiliaryHistory_outerFaceIndex_eq_row_or_dot {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryOuterDefect X.history.lower)
    (x : Square) (j : Fin 3) (q : CylOrientedFace (cylRot 0 (auxiliaryPeriodMap S))) :
    let P' := cylRot 0 (auxiliaryPeriodMap S)
    let σ := axisRotatedConfig 0 (auxiliaryReference S)
    q ∈ cylOrientedFace P' '' orientedReferenceFaces σ ∧
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j) ↔
      (j = 2 ∧ q = cylOrientedFace P'
        (((x.1, x.2, TiltedIsing.columnHeight σ x - 1), 2), true)) ∨
      ∃ w : Fin 2, j = verticalWallNormal w ∧
        ∃ k < (verticalWallRow σ x w).length,
          q = cylOrientedFace P'
            (((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k), j), true) := by
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := by
    intro hz
    have hd : d.val ∈ X.history.lower.outerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).1 hz, Finset.notMem_empty] at hd
  have hm := auxiliaryReference_isMonotone S
  have hm' : IsMonotoneSurface (axisRotatedConfig 0 (auxiliaryReference S)) := by
    refine ⟨?_, ?_, antitoneIn_two_rot hm.1⟩
    · rintro ⟨a, b, c⟩
      exact hm.2.1 (c, a, b)
    · rintro ⟨a, b, c⟩
      exact hm.2.2 (c, a, b)
  have he := hasVerticalEnds_rot (auxiliaryReference_hasFiberEnds S 0 hactive)
  have hg := graphConfiguration_of_verticalAntitone _ (hasFiberEnds_two_of_verticalEnds he) hm'.2.2
  exact cylVerticalFaceIndex_eq_row_or_dot (cylPeriodic_rot (auxiliaryReference_periodic S))
    hm' hg x j q

private theorem cylAxisDefect_two_card_le_excess_of_rotated {i : Fin 3} {σ : Cube → Bool}
    (d : CylAxisDefect P i σ) (hne : d.support.Nonempty)
    (hno : CylNoVerticalPeriod (cylRot i P)) (hfin : CylFiniteIndex (cylRot i P))
    (hper : CylPeriodic P σ) (hends : HasFiberEnds i σ) (hanti : AntitoneIn i σ)
    (hnb : PlaneNoBubble (axisRotatedConfig i d.configuration)) :
    2 * (d.support.ncard : ℝ) ≤ (cylEnergy P d.configuration : ℝ) - cylEnergy P σ := by
  let P' := cylRot i P
  let Q := cylQuotient P' hno hfin
  let d' := cylRotDefect d hnb
  have hper' : CylPeriodic P' (axisRotatedConfig i σ) := cylPeriodic_rot hper
  have he' : HasVerticalEnds (axisRotatedConfig i σ) := hasVerticalEnds_rot hends
  have ha' : AntitoneIn 2 (axisRotatedConfig i σ) := antitoneIn_two_rot hanti
  let h := cylQuotientHeight hno hfin hper' he'
  let f := cylDefectFiber P' (hinj := hno) (hfin := hfin) hper' he' d'
  let D := cylDefectSupportFinset (hinj := hno) (hfin := hfin) hper' he' d'
  have hD := coe_cylDefectSupportFinset (hinj := hno) (hfin := hfin) hper' he' ha' d'
  have hcard : D.card = d.support.ncard :=
    (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard hD)
  have hq := quotientFiberExcess_ge_two_card Q h f
  change 2 * D.card ≤ quotientFiberExcess Q h f at hq
  rw [hcard] at hq
  have hqr : 2 * (d.support.ncard : ℝ) ≤ (quotientFiberExcess Q h f : ℝ) := by exact_mod_cast hq
  rw [cylDefectFiber_excess (hinj := hno) (hfin := hfin) hper' he' ha' d' hne] at hqr
  change 2 * (d.support.ncard : ℝ) ≤
    (cylEnergy P' (axisRotatedConfig i d.configuration) : ℝ) -
      cylEnergy P' (axisRotatedConfig i σ) at hqr
  rw [cylEnergy_rot, cylEnergy_rot] at hqr
  exact hqr

/-- The outer incidence budget is paid by the actual outer defect's excess. -/
theorem auxiliaryHistory_outerFootprint_indices_energy {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryOuterDefect X.history.lower) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 0 P
    let σ := auxiliaryReference S
    ∃ I : Finset (CylAxisSquareTorus P' 2 × Fin 3),
      (I.card : ℝ) ≤ 38 * cylHistoryDefectExcess X.history.lower (Sum.inl d) ∧
      cylRotOrbitEquiv P 0 '' (cylOrientedFace P ''
        cylHistoryAssignedFootprint X.history.lower (Sum.inl d)) =
        {q ∈ cylOrientedFace P' '' orientedReferenceFaces (axisRotatedConfig 0 σ) |
          cylVerticalFaceIndex q ∈ I} := by
  have ha : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := by
    intro hz
    have hd : d.val ∈ X.history.lower.outerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).1 hz, Finset.notMem_empty] at hd
  have he := cylAxisDefect_two_card_le_excess_of_rotated d.val
    (X.history.lower.outerSupportsNonempty d.val d.property)
    (cylRotNoVerticalPeriod_auxiliary S 0 (Nat.pos_of_ne_zero ha))
    (cylRotFiniteIndex_auxiliary S 0 (Nat.pos_of_ne_zero ha))
    (auxiliaryReference_periodic S) (auxiliaryReference_hasFiberEnds S 0 ha)
    (auxiliaryReference_isMonotone S).1 ((X.outerStep.2 ha).2 d.val d.property)
  obtain ⟨I, hI, hfoot⟩ := auxiliaryHistory_outerFootprint_indices X d
  refine ⟨I, ?_, hfoot⟩
  have hIR : (I.card : ℝ) ≤ 75 * (d.val.support.ncard : ℝ) := by exact_mod_cast hI
  change (I.card : ℝ) ≤ 38 * ((cylEnergy (auxiliaryPeriodMap S) d.val.configuration : ℝ) -
    cylEnergy (auxiliaryPeriodMap S) (auxiliaryReference S))
  linarith [Nat.cast_nonneg (α := ℝ) d.val.support.ncard]

/-- The inner incidence budget before carrying is paid by the actual inner
defect's excess. Outer pieces reused in the carried footprint keep their
original outer owner and its own budget. -/
theorem auxiliaryHistory_innerFootprint_indices_energy {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryInnerDefect X.history.lower) :
    let P := auxiliaryPeriodMap S
    let P' := cylRot 1 P
    let σ := X.history.lower.intermediate
    ∃ I : Finset (CylAxisSquareTorus P' 2 × Fin 3),
      (I.card : ℝ) ≤ 38 * cylHistoryDefectExcess X.history.lower (Sum.inr d) ∧
      cylRotOrbitEquiv P 1 '' (cylOrientedFace P '' cylHistoryInnerFootprint X.history.lower d) =
        {q ∈ cylOrientedFace P' '' orientedReferenceFaces (axisRotatedConfig 1 σ) |
          cylVerticalFaceIndex q ∈ I} := by
  have ha : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 := by
    intro hz
    have hd : d.val ∈ X.history.lower.innerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).2 hz, Finset.notMem_empty] at hd
  have he := cylAxisDefect_two_card_le_excess_of_rotated d.val
    (X.history.lower.innerSupportsNonempty d.val d.property)
    (cylRotNoVerticalPeriod_auxiliary S 1 (Nat.pos_of_ne_zero ha))
    (cylRotFiniteIndex_auxiliary S 1 (Nat.pos_of_ne_zero ha))
    X.history.lower.intermediatePeriodic.1 (X.innerStep.2 ha).2.1
    (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos)
    ((X.innerStep.2 ha).2.2 d.val d.property)
  obtain ⟨I, hI, hfoot⟩ := auxiliaryHistory_innerFootprint_indices X d
  refine ⟨I, ?_, hfoot⟩
  have hIR : (I.card : ℝ) ≤ 75 * (d.val.support.ncard : ℝ) := by exact_mod_cast hI
  change (I.card : ℝ) ≤ 38 * ((cylEnergy (auxiliaryPeriodMap S) d.val.configuration : ℝ) -
    cylEnergy (auxiliaryPeriodMap S) X.history.lower.intermediate)
  linarith [Nat.cast_nonneg (α := ℝ) d.val.support.ncard]

end
end TiltedIsing.Impl.Interface
