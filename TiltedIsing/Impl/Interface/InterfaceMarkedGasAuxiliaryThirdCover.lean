-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCoverSlots
public import TiltedIsing.Impl.Interface.InterfaceThirdStageCover
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # The third-stage reference rows and dots of an auxiliary history -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- The slot and normal of a face orbit. The slot homomorphism is induced by
the projection along the vertical sorting fibres. -/
def cylVerticalFaceIndex (q : CylOrientedFace P) : CylAxisSquareTorus P 2 × Fin 3 :=
  (QuotientAddGroup.map P.range (CylAxisPeriods P 2) (axisProjection 2)
    (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩) q.1.1, q.1.2)

theorem cylVerticalFaceIndex_mk (q : OrientedReferenceFace) :
    cylVerticalFaceIndex (cylOrientedFace P q) =
      ((QuotientAddGroup.mk (axisPlanePoint 2 q.1.1) : CylAxisSquareTorus P 2), q.1.2) := rfl

/-- At most one dot and two wall incidences per transverse slot, with a wall
included only when both of its endpoints are in the neighbourhood. -/
def cylVerticalCoverIndices (D : Finset (CylAxisSquareTorus P 2)) :
    Finset (CylAxisSquareTorus P 2 × Fin 3) :=
  let Sl := cylCoverSlots P 2 D
  (Sl ×ˢ Finset.univ).filter fun a =>
    a.1 + (QuotientAddGroup.mk (axisProjection 2 (TiltedIsing.unitVec a.2)) :
      CylAxisSquareTorus P 2) ∈ Sl

theorem cylVerticalCoverIndices_card_le (D : Finset (CylAxisSquareTorus P 2)) :
    (cylVerticalCoverIndices D).card ≤ 75 * D.card := by
  unfold cylVerticalCoverIndices
  calc
    _ ≤ (cylCoverSlots P 2 D ×ˢ (Finset.univ : Finset (Fin 3))).card :=
      Finset.card_filter_le _ _
    _ = 3 * (cylCoverSlots P 2 D).card := by simp [Finset.card_product, mul_comm]
    _ ≤ _ := by have := cylCoverSlots_card_le P 2 D; omega

theorem cylVerticalCoverIndex_mk_iff (D : Finset (CylAxisSquareTorus P 2))
    (q : OrientedReferenceFace) :
    cylVerticalFaceIndex (cylOrientedFace P q) ∈ cylVerticalCoverIndices D ↔
      axisPlanePoint 2 q.1.1 ∈ nbhd2 (cylAxisSupportLift P 2 (D : Set _)) ∧
      axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        nbhd2 (cylAxisSupportLift P 2 (D : Set _)) := by
  rw [cylVerticalFaceIndex_mk]
  simp only [cylVerticalCoverIndices, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  have h : axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2) =
      axisPlanePoint 2 q.1.1 + axisProjection 2 (TiltedIsing.unitVec q.1.2) :=
    (axisProjection 2).map_add _ _
  rw [h, ← QuotientAddGroup.mk_add]
  rw [mk_mem_cylCoverSlots_iff, mk_mem_cylCoverSlots_iff]

/-- Cylinder face orbits of the third-stage footprint are precisely the reference
face orbits in the selected transverse incidences. -/
theorem cylVerticalFootprint_eq_indices (σ : Cube → Bool)
    (D : Finset (CylAxisSquareTorus P 2)) :
    cylOrientedFace P '' axisReferenceFootprint 2 σ (nbhd2 (cylAxisSupportLift P 2 (D : Set _))) =
      {q ∈ cylOrientedFace P '' orientedReferenceFaces σ |
        cylVerticalFaceIndex q ∈ cylVerticalCoverIndices D} := by
  ext q
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb.1, rfl⟩, (cylVerticalCoverIndex_mk_iff D b).mpr hb.2⟩
  · rintro ⟨⟨b, hb, rfl⟩, hidx⟩
    exact ⟨b, ⟨hb, (cylVerticalCoverIndex_mk_iff D b).mp hidx⟩, rfl⟩

/-- Read a reference orbit at any chosen representative of its transverse slot. -/
theorem cylVerticalFace_exists_at_slotRep {σ : Cube → Bool} (hper : CylPeriodic P σ)
    {q : CylOrientedFace P} (hq : q ∈ cylOrientedFace P '' orientedReferenceFaces σ)
    (x : Square) (hx : (QuotientAddGroup.mk x : CylAxisSquareTorus P 2) =
      (cylVerticalFaceIndex q).1) :
    ∃ z : ℤ, (((x.1, x.2, z), (cylVerticalFaceIndex q).2), q.2) ∈ orientedReferenceFaces σ ∧
      cylOrientedFace P (((x.1, x.2, z), (cylVerticalFaceIndex q).2), q.2) = q := by
  obtain ⟨⟨⟨c, j⟩, b⟩, hc, rfl⟩ := hq
  rw [cylVerticalFaceIndex_mk] at hx ⊢
  rcases QuotientAddGroup.eq_iff_sub_mem.mp hx with ⟨t, ht⟩
  have hp : axisProjection 2 (P t) = x - axisPlanePoint 2 c := ht
  have he : c + P t = (x.1, x.2, c.2.2 + (P t).2.2) := by
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    change (P t).1 = x.1 - c.1 at h1
    change (P t).2.1 = x.2 - c.2.1 at h2
    ext <;> simp [h1, h2]
  use c.2.2 + (P t).2.2
  rw [← he]
  constructor
  · have he' : c + P t + TiltedIsing.unitVec j = (c + TiltedIsing.unitVec j) + P t := by abel
    change σ (c + P t) ≠ σ (c + P t + TiltedIsing.unitVec j) ∧ σ (c + P t) = b
    rw [he', hper t c, hper t (c + TiltedIsing.unitVec j)]
    exact hc
  · have hq' : (QuotientAddGroup.mk (c + P t) : Cube ⧸ P.range) = QuotientAddGroup.mk c := by
      exact QuotientAddGroup.eq_iff_sub_mem.mpr
        (by simp)
    simp [cylOrientedFace, hq']

/-- One incidence on a monotone graph is exactly a dot or the full wall of the
appropriate normal, read on the chosen lifted column. -/
theorem cylVerticalFaceIndex_eq_row_or_dot {σ : Cube → Bool} (hper : CylPeriodic P σ)
    (hm : IsMonotoneSurface σ) (hg : IsGraphConfiguration σ)
    (x : Square) (j : Fin 3) (q : CylOrientedFace P) :
    q ∈ cylOrientedFace P '' orientedReferenceFaces σ ∧
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j) ↔
      (j = 2 ∧ q = cylOrientedFace P
        (((x.1, x.2, TiltedIsing.columnHeight σ x - 1), 2), true)) ∨
      ∃ w : Fin 2, j = verticalWallNormal w ∧
        ∃ k < (verticalWallRow σ x w).length,
          q = cylOrientedFace P
            (((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k), j), true) := by
  constructor
  · rintro ⟨hq, hi⟩
    obtain ⟨z, hz, he⟩ := cylVerticalFace_exists_at_slotRep hper hq x
      ((congrArg Prod.fst hi).symm)
    have hj := congrArg Prod.snd hi
    simp only [hj] at hz he
    obtain ⟨hb, hface⟩ := orientedReferenceFace_positive_of_monotone σ hm _ hz
    rcases normal_cases j with rfl | ⟨w, rfl⟩
    · left
      exact ⟨rfl, by rw [← he, hb, (isSurfacePlaquette_dot_iff hg x z).mp hface]⟩
    · right
      have hlen := verticalWallRow_length_eq hg hm x w
      rw [isSurfacePlaquette_wall_iff hg] at hface
      let k := (TiltedIsing.columnHeight σ x - 1 - z).toNat
      have hk : k < (verticalWallRow σ x w).length := by dsimp [k]; omega
      have hz' : TiltedIsing.columnHeight σ x - 1 - (k : ℤ) = z := by dsimp [k]; omega
      exact ⟨w, rfl, k, hk, by rw [← he, hb, hz']⟩
  · rintro (⟨rfl, rfl⟩ | ⟨w, rfl, k, hk, rfl⟩)
    · have h := (isSurfacePlaquette_dot_iff hg x _).mpr rfl
      exact ⟨⟨_, ⟨by simp [IsReferencePlaquette, h.1, h.2], h.1⟩, rfl⟩, rfl⟩
    · have h := verticalWallRow_face hg hm x w k hk
      exact ⟨⟨_, ⟨by simp [IsReferencePlaquette, h.1, h.2], h.1⟩, rfl⟩, rfl⟩

private theorem auxiliaryHistory_vertical_active_of_defect {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : ↥X.history.verticalDefects) :
    0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 := by
  apply Nat.pos_of_ne_zero
  intro h
  have hd : d.val ∈ X.history.verticalDefects := d.property
  simp only [X.verticalIdentityOfInactive h, Finset.notMem_empty] at hd

/-- The old footprint of an actual third-stage defect is covered by at most
75 incidences per support slot (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). Each
face belongs to the piece indexed by its transverse slot and normal. -/
theorem auxiliaryHistory_verticalFootprint_indices {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : ↥X.history.verticalDefects) :
    let P := auxiliaryPeriodMap S
    ∃ I : Finset (CylAxisSquareTorus P 2 × Fin 3),
      I.card ≤ 75 * d.val.support.ncard ∧
      cylOrientedFace P '' cylInterfaceBaseAssignedFootprint X.history.lower
        X.history.verticalDefects (Sum.inr d) =
        {q ∈ cylOrientedFace P '' orientedReferenceFaces (auxiliaryReference S) |
          cylVerticalFaceIndex q ∈ I} := by
  intro P
  have : (CylAxisPeriods P 2).FiniteIndex :=
    cylFiniteIndex_auxiliary S (auxiliaryHistory_vertical_active_of_defect X d)
  let D := (Set.toFinite d.val.support).toFinset
  have hD : (D : Set _) = d.val.support := (Set.toFinite _).coe_toFinset
  refine ⟨cylVerticalCoverIndices D, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ (Set.toFinite d.val.support)]
    exact cylVerticalCoverIndices_card_le D
  · rw [← cylVerticalFootprint_eq_indices, hD]
    rfl

/-- Read the incidences of an actual auxiliary third-stage defect as complete
walls and dots on its reference. Existence of the defect gives activity of the
vertical step and hence the graph property of the reference. -/
theorem auxiliaryHistory_verticalFaceIndex_eq_row_or_dot {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : ↥X.history.verticalDefects)
    (x : Square) (j : Fin 3) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    let P := auxiliaryPeriodMap S
    let σ := auxiliaryReference S
    q ∈ cylOrientedFace P '' orientedReferenceFaces σ ∧
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j) ↔
      (j = 2 ∧ q = cylOrientedFace P
        (((x.1, x.2, TiltedIsing.columnHeight σ x - 1), 2), true)) ∨
      ∃ w : Fin 2, j = verticalWallNormal w ∧
        ∃ k < (verticalWallRow σ x w).length,
          q = cylOrientedFace P
            (((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k), j), true) := by
  have hm := auxiliaryReference_isMonotone S
  have he := auxiliaryReference_hasFiberEnds S 2 (auxiliaryHistory_vertical_active_of_defect X d).ne'
  exact cylVerticalFaceIndex_eq_row_or_dot (auxiliaryReference_periodic S) hm
    (graphConfiguration_of_verticalAntitone _ he hm.2.2) x j q

/-- A reference face orbit lies in the old footprints of at most 25
actual third-stage defects. Membership can be tested on the same lift
for every defect, including when their supports cross a transverse seam. -/
theorem auxiliaryHistory_verticalFootprint_multiplicity_le {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    (X.history.verticalDefects.attach.filter fun d => q ∈ cylOrientedFace (auxiliaryPeriodMap S) ''
      cylInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects
        (Sum.inr d)).card ≤ 25 := by
  let P := auxiliaryPeriodMap S
  let F := X.history.verticalDefects
  let φ := auxiliaryReference S
  let A := F.attach.filter fun d => q ∈ cylOrientedFace P ''
    cylInterfaceBaseAssignedFootprint X.history.lower F (Sum.inr d)
  change A.card ≤ 25
  by_cases hA : A.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hA
    obtain ⟨I₀, _, hI₀⟩ := auxiliaryHistory_verticalFootprint_indices X d₀
    have hq : q ∈ cylOrientedFace P '' orientedReferenceFaces φ := by
      have hmem := (Finset.mem_filter.mp hd₀).2
      rw [hI₀] at hmem
      exact hmem.1
    obtain ⟨r, hr, rfl⟩ := hq
    let v := axisPlanePoint 2 r.1.1
    let B := F.filter fun d => v ∈ nbhd2 (cylAxisSupportLift P 2 d.support)
    have hAB : A.map (Function.Embedding.subtype (· ∈ F)) ⊆ B := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      have hi : (CylAxisPeriods P 2).FiniteIndex :=
        cylFiniteIndex_auxiliary S (auxiliaryHistory_vertical_active_of_defect X a)
      let D := (Set.toFinite a.val.support).toFinset
      have hD : (D : Set _) = a.val.support := (Set.toFinite _).coe_toFinset
      have hmem : cylOrientedFace P r ∈ cylOrientedFace P ''
          axisReferenceFootprint 2 φ (nbhd2 (cylAxisSupportLift P 2 (D : Set _))) := by
        rw [hD]
        exact (Finset.mem_filter.mp ha).2
      rw [cylVerticalFootprint_eq_indices] at hmem
      have hnear := ((cylVerticalCoverIndex_mk_iff D r).mp hmem.2).1
      rw [hD] at hnear
      exact Finset.mem_filter.mpr ⟨a.property, hnear⟩
    have hb := auxiliaryHistory_vertical_nbhd2_blockCount X v
    calc
      A.card = (A.map (Function.Embedding.subtype (· ∈ F))).card := (Finset.card_map _).symm
      _ ≤ B.card := Finset.card_le_card hAB
      _ ≤ 25 := hb
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-- The actual third-stage incidence count is bounded by 38 times the
defect's energy excess at that inverse step (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]). -/
theorem auxiliaryHistory_verticalFootprint_indices_energy {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : ↥X.history.verticalDefects) :
    let P := auxiliaryPeriodMap S
    ∃ I : Finset (CylAxisSquareTorus P 2 × Fin 3),
      (I.card : ℝ) ≤ 38 * ((cylEnergy P d.val.configuration : ℝ) -
        cylEnergy P X.history.lower.finalSurface) ∧
      cylOrientedFace P '' cylInterfaceBaseAssignedFootprint X.history.lower
        X.history.verticalDefects (Sum.inr d) =
        {q ∈ cylOrientedFace P '' orientedReferenceFaces (auxiliaryReference S) |
          cylVerticalFaceIndex q ∈ I} := by
  intro P
  let R := X.history.lower.finalSurface
  have hS := auxiliaryHistory_vertical_active_of_defect X d
  let hno := cylNoVerticalPeriod_auxiliary S hS
  let hfin := cylFiniteIndex_auxiliary S hS
  let Q := cylQuotient P hno hfin
  have hper : CylPeriodic P R := X.history.lower.finalPeriodic.1
  have hends : HasVerticalEnds R := X.history.lower.finalPeriodic.2
  have hanti : AntitoneIn 2 R := X.history.lower.finalSos
  let f := cylDefectFiber P (hinj := hno) (hfin := hfin) hper hends d.val
  have hsupport := coe_cylDefectSupportFinset (hinj := hno) (hfin := hfin) hper hends hanti d.val
  have hcard : (cylDefectSupportFinset (hinj := hno) (hfin := hfin) hper hends d.val).card =
      d.val.support.ncard := by
    exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard hsupport)
  have htwo := quotientFiberExcess_ge_two_card Q (cylQuotientHeight hno hfin hper hends) f
  change 2 * (cylDefectSupportFinset (hinj := hno) (hfin := hfin) hper hends d.val).card ≤
    quotientFiberExcess Q (cylQuotientHeight hno hfin hper hends) f at htwo
  rw [hcard] at htwo
  have he := cylDefectFiber_excess (hinj := hno) (hfin := hfin) hper hends hanti d.val
    (X.history.verticalNonempty d.val d.property)
  have htwoR : 2 * (d.val.support.ncard : ℝ) ≤
      (quotientFiberExcess Q (cylQuotientHeight hno hfin hper hends) f : ℝ) := by
    exact_mod_cast htwo
  rw [he] at htwoR
  obtain ⟨I, hI, hfoot⟩ := auxiliaryHistory_verticalFootprint_indices X d
  refine ⟨I, ?_, hfoot⟩
  have hIR : (I.card : ℝ) ≤ 75 * (d.val.support.ncard : ℝ) := by exact_mod_cast hI
  linarith [Nat.cast_nonneg (α := ℝ) d.val.support.ncard]

end
end TiltedIsing.Impl.Interface
