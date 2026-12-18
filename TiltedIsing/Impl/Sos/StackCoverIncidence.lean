-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverQuotientEnergy
public import TiltedIsing.Impl.Sos.StackCoverIncidenceRows
public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open Classical

noncomputable section

private theorem sosStackCover_cardSubtypeEqFilter {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Fintype.card {x : α // p x} = (Finset.univ.filter p).card := by
  classical
  let S := Finset.univ.filter p
  let e : {x : α // p x} ≃ ↥S := {
    toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
    invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl }
  calc
    Fintype.card {x : α // p x} = Fintype.card ↥S := Fintype.card_congr e
    _ = S.card := Fintype.card_coe S

/-- The finite quotient tiles of the final monotone reference. A tile is an actual oriented
physical face orbit of `φ`, not a chosen lift (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
abbrev SosStackCoverTile (n Θ₁ Θ₂ : ℕ+)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) :=
  ↥(Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ.1)

/-- The physical reference has finitely many quotient tiles, with their count supplied by its
actual finite-cell Ising energy. -/
noncomputable instance sosStackCoverTileFintype {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) : Fintype (SosStackCoverTile n Θ₁ Θ₂ φ) := by
  let M := Classical.choose φ.2
  have hM := Classical.choose_spec φ.2
  have hfinite := (Interface.interfaceQuotientFaces_finite_area n Θ₁ Θ₂ M φ.1 hM).1
  letI : Finite (SosStackCoverTile n Θ₁ Θ₂ φ) := hfinite.to_subtype
  exact Fintype.ofFinite _

noncomputable instance sosStackCoverTileDecidableEq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) : DecidableEq (SosStackCoverTile n Θ₁ Θ₂ φ) :=
  Classical.decEq _

/-- The outer and inner transverse tori are finite quotient types. -/
noncomputable instance sosStackCoverAxisSquareTorusFintype {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) :
    Fintype (AxisSquareTorus n Θ₁ Θ₂ i) := by
  letI : Finite (AxisSquareTorus n Θ₁ Θ₂ i) := axisSquareTorus_finite n Θ₁ Θ₂ i
  exact Fintype.ofFinite _

def sosStackCoverAxisRepresentative {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (v : AxisSquareTorus n Θ₁ Θ₂ i) : Square := Classical.choose (Quotient.exists_rep v)

/-- The quotient images of the radius-two blocks around representatives of a defect's support.
This is the finite set of candidate dot and wall-stack slots carried by that defect. -/
noncomputable def axisDefectStackCoverSlots {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : Finset (AxisSquareTorus n Θ₁ Θ₂ i) := by
  classical
  letI : Finite (AxisSquareTorus n Θ₁ Θ₂ i) := axisSquareTorus_finite n Θ₁ Θ₂ i
  let S := (Set.toFinite d.support).toFinset
  exact S.biUnion fun v =>
    (footprintSquareBlock (sosStackCoverAxisRepresentative v)).image
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)

/-- A slot list has at most twenty-five candidates per defect square. Collisions on a short
quotient only decrease its cardinality. -/
theorem axisDefectStackCoverSlots_card_le {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectStackCoverSlots d).card ≤ 25 * d.support.ncard := by
  classical
  letI : Finite (AxisSquareTorus n Θ₁ Θ₂ i) := axisSquareTorus_finite n Θ₁ Θ₂ i
  let S := (Set.toFinite d.support).toFinset
  have hblock (v : S) :
      ((footprintSquareBlock (sosStackCoverAxisRepresentative v.1)).image
        (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)).card ≤ 25 := by
    calc
      _ ≤ (footprintSquareBlock (sosStackCoverAxisRepresentative v.1)).card := Finset.card_image_le
      _ = 25 := footprintSquareBlock_card _
  have hsum :
      (S.biUnion fun v =>
        (footprintSquareBlock (sosStackCoverAxisRepresentative v)).image
          (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)).card ≤
        ∑ v ∈ S, 25 := by
    calc
      _ ≤ ∑ v ∈ S,
          ((footprintSquareBlock (sosStackCoverAxisRepresentative v)).image
            (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ S, 25 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hblock ⟨v, hv⟩
  have hScard : S.card = d.support.ncard := by
    dsimp [S]
    exact (Set.ncard_eq_toFinset_card d.support (Set.toFinite d.support)).symm
  calc
    (axisDefectStackCoverSlots d).card =
        (S.biUnion fun v =>
          (footprintSquareBlock (sosStackCoverAxisRepresentative v)).image
            (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)).card := by
      rfl
    _ ≤ ∑ v ∈ S, 25 := hsum
    _ = 25 * S.card := by simp [Nat.mul_comm]
    _ = 25 * d.support.ncard := by rw [hScard]

private theorem sosStackCover_dist_le_two_mem_block' (v x : Square)
    (h : sqStarDist v x ≤ 2) : x ∈ footprintSquareBlock v := by
  have hsup : max (Int.natAbs (v.1 - x.1)) (Int.natAbs (v.2 - x.2)) ≤ 2 := by
    simpa [sqStarDist_eq_supDist] using h
  have hx₁ : (v.1 - x.1) ^ 2 ≤ 4 := by
    have hNat : Int.natAbs (v.1 - x.1) ≤ Int.natAbs (2 : ℤ) := by
      exact le_trans (le_max_left _ _) hsup
    have hsq := (Int.natAbs_le_iff_sq_le).mp hNat
    simpa using hsq
  have hx₂ : (v.2 - x.2) ^ 2 ≤ 4 := by
    have hNat : Int.natAbs (v.2 - x.2) ≤ Int.natAbs (2 : ℤ) := by
      exact le_trans (le_max_right _ _) hsup
    have hsq := (Int.natAbs_le_iff_sq_le).mp hNat
    simpa using hsq
  simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]
  constructor <;> constructor <;> nlinarith

private theorem sosStackCover_nbhd2_exists_dist {D : Set Square} (hD : D.Nonempty)
    {v : Square} (hv : v ∈ nbhd2 D) : ∃ x ∈ D, sqStarDist v x ≤ 2 := by
  change sInf ((fun y => (sqStarDist v y : WithTop ℕ)) '' D) ≤ 2 at hv
  obtain ⟨x, hx, hmin⟩ := csInf_mem (hD.image fun y => (sqStarDist v y : WithTop ℕ))
  refine ⟨x, hx, ?_⟩
  rw [← hmin] at hv
  exact WithTop.coe_le_coe.mp hv

/-- Every reference-face base point selected by a radius-two defect footprint belongs to one
of the quotient 5-by-5 slots around a support square. The selected support lift and the chosen
representative may differ by a transverse period; translating the radius-two displacement
preserves its quotient slot (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem axisDefectStackCoverSlot_mem_of_nbhd2 {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hne : d.support.Nonempty) (v : Square)
    (hv : v ∈ nbhd2 (axisSupportLift i d.support)) :
    (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) ∈ axisDefectStackCoverSlots d := by
  classical
  obtain ⟨x, hx, hdist⟩ := sosStackCover_nbhd2_exists_dist
    (show (axisSupportLift i d.support).Nonempty from by
      obtain ⟨q, hq⟩ := hne
      obtain ⟨y, hy⟩ := Quotient.exists_rep q
      refine ⟨y, ?_⟩
      change (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
      simpa [hy] using hq) hv
  let qx : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk x
  have hqx : qx ∈ d.support := by
    change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
    exact hx
  let r := sosStackCoverAxisRepresentative qx
  have hr : (QuotientAddGroup.mk r : AxisSquareTorus n Θ₁ Θ₂ i) = qx :=
    Classical.choose_spec (Quotient.exists_rep qx)
  have hperiod : x - r ∈ (axisPeriodMap n Θ₁ Θ₂ i).range := by
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    simpa [qx] using hr.symm
  have hblock : r + (v - x) ∈ footprintSquareBlock r := by
    have hsup : max (Int.natAbs (v.1 - x.1)) (Int.natAbs (v.2 - x.2)) ≤ 2 := by
      simpa [sqStarDist_eq_supDist] using hdist
    have h₁ : (v.1 - x.1) ^ 2 ≤ 4 := by
      have hNat : Int.natAbs (v.1 - x.1) ≤ Int.natAbs (2 : ℤ) :=
        le_trans (le_max_left _ _) hsup
      simpa using (Int.natAbs_le_iff_sq_le).mp hNat
    have h₂ : (v.2 - x.2) ^ 2 ≤ 4 := by
      have hNat : Int.natAbs (v.2 - x.2) ≤ Int.natAbs (2 : ℤ) :=
        le_trans (le_max_right _ _) hsup
      simpa using (Int.natAbs_le_iff_sq_le).mp hNat
    simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    constructor <;> constructor <;> nlinarith
  have hslot : (QuotientAddGroup.mk (r + (v - x)) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk v := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hsub : (r + (v - x)) - v = -(x - r) := by ext <;> simp <;> ring
    rw [hsub]
    exact (axisPeriodMap n Θ₁ Θ₂ i).range.neg_mem hperiod
  unfold axisDefectStackCoverSlots
  apply Finset.mem_biUnion.mpr
  refine ⟨qx, ?_, ?_⟩
  · simpa [qx] using hqx
  · apply Finset.mem_image.mpr
    exact ⟨r + (v - x), hblock, hslot⟩

/-- Outer footprint faces projected to quotient tiles. The source's dot and complete-wall
selection is exactly `historyOuterFootprint` on the common lift. -/
noncomputable def sosStackCoverOuterFootprintTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (a : Interface.HistoryOuterDefect h) :
    Finset (SosStackCoverTile n Θ₁ Θ₂ φ) := by
  classical
  exact Finset.univ.filter fun t =>
    ∃ q ∈ Interface.historyOuterFootprint h a,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1

/-- The inner portion of the carried stack cover consists of common faces of the inner
footprint with the final reference, projected to quotient tiles. -/
noncomputable def sosStackCoverInnerFootprintTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (g : Interface.HistoryInnerDefect h) :
    Finset (SosStackCoverTile n Θ₁ Θ₂ φ) := by
  classical
  exact Finset.univ.filter fun t =>
    ∃ q ∈ Interface.historyInnerFootprint h g ∩ Interface.orientedReferenceFaces φ.1,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1

/-- The three outer occurrence types at a slot are its dot and two wall orientations. -/
def sosOuterPieceNormal (k : Fin 3) : Fin 3 := k

/-- The three inner occurrences at a slot are its dot and the two wall stacks normal to `x₁`
and `x₃`. -/
def sosInnerPieceNormal (k : Fin 3) : Fin 3 :=
  if k = 0 then 1 else if k = 1 then 0 else 2

private theorem sosInnerPieceNormal_injective : Function.Injective sosInnerPieceNormal := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [sosInnerPieceNormal] at hab ⊢

private theorem sosInnerPieceNormal_involutive (j : Fin 3) :
    sosInnerPieceNormal (sosInnerPieceNormal j) = j := by
  fin_cases j <;> simp [sosInnerPieceNormal]

/-- Outer dot and wall-stack occurrences are indexed by an actual defect in the carried
component, a quotient transverse slot from its radius-two blocks, and a face-normal label. -/
def SosStackCoverOuterOccurrence {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :=
  {x : Interface.HistoryOuterDefect h × AxisSquareTorus n Θ₁ Θ₂ 0 × Fin 3 //
    Sum.inl x.1 ∈ C.supp ∧ x.2.1 ∈ axisDefectStackCoverSlots x.1.1}

/-- Inner dot and common-row occurrences use the separate direction-one transverse quotient. -/
def SosStackCoverInnerOccurrence {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :=
  {x : Interface.HistoryInnerDefect h × AxisSquareTorus n Θ₁ Θ₂ 1 × Fin 3 //
    Sum.inr x.1 ∈ C.supp ∧ x.2.1 ∈ axisDefectStackCoverSlots x.1.1}

noncomputable instance sosStackCoverOuterOccurrenceFintype {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Fintype (SosStackCoverOuterOccurrence h C) := by
  classical
  letI : Fintype (Interface.HistoryOuterDefect h ×
      AxisSquareTorus n Θ₁ Θ₂ 0 × Fin 3) := inferInstance
  exact Fintype.ofFinset
    (Finset.univ.filter fun x =>
      Sum.inl x.1 ∈ C.supp ∧ x.2.1 ∈ axisDefectStackCoverSlots x.1.1)
    (by
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)

noncomputable instance sosStackCoverInnerOccurrenceFintype {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Fintype (SosStackCoverInnerOccurrence h C) := by
  classical
  letI : Fintype (Interface.HistoryInnerDefect h ×
      AxisSquareTorus n Θ₁ Θ₂ 1 × Fin 3) := inferInstance
  exact Fintype.ofFinset
    (Finset.univ.filter fun x =>
      Sum.inr x.1 ∈ C.supp ∧ x.2.1 ∈ axisDefectStackCoverSlots x.1.1)
    (by
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)

/-- The finite quotient piece indices for a carried component: outer dots/stacks and inner
dots/common rows, with the two distinct axis quotients retained. -/
abbrev SosStackCoverPieceIndex {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :=
  SosStackCoverOuterOccurrence h C ⊕ SosStackCoverInnerOccurrence h C

noncomputable instance sosStackCoverPieceIndexFintype {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Fintype (SosStackCoverPieceIndex h C) := inferInstance

/-- The owner defect of one actual singleton or stack-row occurrence. -/
def sosStackCoverOccurrenceOwner {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) : Interface.HistoryDefect h :=
  match i with
  | Sum.inl a => Sum.inl a.1.1
  | Sum.inr g => Sum.inr g.1.1

/-- The lifted face occurrences in one indexed dot or wall-stack piece. The normal label
separates dots from walls, and the quotient slot fixes the supporting column or edge. -/
def sosStackCoverOccurrenceFaces {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) : Set Interface.OrientedReferenceFace := by
  cases i with
  | inl a =>
      exact {q | q ∈ Interface.historyOuterFootprint h a.1.1 ∧
        q.1.2 = sosOuterPieceNormal a.1.2.2 ∧
        (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
          a.1.2.1}
  | inr g =>
      exact {q | q ∈ Interface.historyInnerFootprint h g.1.1 ∩
          Interface.orientedReferenceFaces φ.1 ∧
        q.1.2 = sosInnerPieceNormal g.1.2.2 ∧
        (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) =
          g.1.2.1}

/-- The finite quotient tiles in one indexed normal-and-slot slice. -/
noncomputable def sosStackCoverOccurrenceTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) : Finset (SosStackCoverTile n Θ₁ Θ₂ φ) := by
  classical
  exact Finset.univ.filter fun t =>
    ∃ q ∈ sosStackCoverOccurrenceFaces i,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1

/-- The local candidate key for one defect: a 5-by-5 quotient slot and one of its three
geometric types (dot, or one of the two wall orientations). -/
abbrev SosStackCoverLocalKey {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :=
  {s : AxisSquareTorus n Θ₁ Θ₂ i // s ∈ axisDefectStackCoverSlots d} × Fin 3

noncomputable instance sosStackCoverLocalKeyFintype {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    Fintype (SosStackCoverLocalKey d) := by
  classical
  letI : Fintype (AxisSquareTorus n Θ₁ Θ₂ i) := inferInstance
  letI : Fintype {s : AxisSquareTorus n Θ₁ Θ₂ i //
      s ∈ axisDefectStackCoverSlots d} :=
    Fintype.ofFinset (axisDefectStackCoverSlots d).attach (by
      intro s
      simp)
  exact inferInstance

/-- Each outer member owns at most three pieces for each slot in its radius-two blocks. -/
theorem sosStackCover_outerOccurrenceCount_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) :
    (Finset.univ.filter fun x : SosStackCoverOuterOccurrence h C => x.1.1 = a).card ≤
      75 * a.1.support.ncard := by
  classical
  letI : Fintype (AxisSquareTorus n Θ₁ Θ₂ 0) := inferInstance
  let S := Finset.univ.filter fun x : SosStackCoverOuterOccurrence h C => x.1.1 = a
  let f : ↥S → SosStackCoverLocalKey a.1 := fun x => by
    refine (⟨⟨x.1.1.2.1, ?_⟩, x.1.1.2.2⟩)
    have hdef := (Finset.mem_filter.mp x.2).2
    have hslot := x.1.2.2
    have hdef' : x.1.1.1 = a.1 := congrArg Subtype.val hdef
    simpa [hdef'] using hslot
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have hkeySlot := congrArg (fun z : SosStackCoverLocalKey a.1 => z.1.1) hxy
    have hkeyKind := congrArg Prod.snd hxy
    have hslots : x.1.1.2.1 = y.1.1.2.1 := hkeySlot
    have hkinds : x.1.1.2.2 = y.1.1.2.2 := hkeyKind
    have hxd := (Finset.mem_filter.mp x.2).2
    have hyd := (Finset.mem_filter.mp y.2).2
    exact Prod.ext (hxd.trans hyd.symm) (Prod.ext hslots hkinds)
  have hcard : Fintype.card ↥S ≤ Fintype.card (SosStackCoverLocalKey a.1) :=
    Fintype.card_le_of_injective f hf
  have hkeycard : Fintype.card (SosStackCoverLocalKey a.1) =
      (axisDefectStackCoverSlots a.1).card * 3 := by
    simp only [SosStackCoverLocalKey, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin]
  have hslotcard := axisDefectStackCoverSlots_card_le a.1
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (SosStackCoverLocalKey a.1) := hcard
    _ = (axisDefectStackCoverSlots a.1).card * 3 := hkeycard
    _ ≤ (25 * a.1.support.ncard) * 3 := Nat.mul_le_mul_right 3 hslotcard
    _ = 75 * a.1.support.ncard := by omega

/-- Each inner member owns at most three pieces for each slot in its radius-two blocks. -/
theorem sosStackCover_innerOccurrenceCount_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) :
    (Finset.univ.filter fun x : SosStackCoverInnerOccurrence h C => x.1.1 = g).card ≤
      75 * g.1.support.ncard := by
  classical
  letI : Fintype (AxisSquareTorus n Θ₁ Θ₂ 1) := inferInstance
  let S := Finset.univ.filter fun x : SosStackCoverInnerOccurrence h C => x.1.1 = g
  let f : ↥S → SosStackCoverLocalKey g.1 := fun x => by
    refine (⟨⟨x.1.1.2.1, ?_⟩, x.1.1.2.2⟩)
    have hdef := (Finset.mem_filter.mp x.2).2
    have hslot := x.1.2.2
    have hdef' : x.1.1.1 = g.1 := congrArg Subtype.val hdef
    simpa [hdef'] using hslot
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have hkeySlot := congrArg (fun z : SosStackCoverLocalKey g.1 => z.1.1) hxy
    have hkeyKind := congrArg Prod.snd hxy
    have hslots : x.1.1.2.1 = y.1.1.2.1 := hkeySlot
    have hkinds : x.1.1.2.2 = y.1.1.2.2 := hkeyKind
    have hxd := (Finset.mem_filter.mp x.2).2
    have hyd := (Finset.mem_filter.mp y.2).2
    exact Prod.ext (hxd.trans hyd.symm) (Prod.ext hslots hkinds)
  have hcard : Fintype.card ↥S ≤ Fintype.card (SosStackCoverLocalKey g.1) :=
    Fintype.card_le_of_injective f hf
  have hkeycard : Fintype.card (SosStackCoverLocalKey g.1) =
      (axisDefectStackCoverSlots g.1).card * 3 := by
    simp only [SosStackCoverLocalKey, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin]
  have hslotcard := axisDefectStackCoverSlots_card_le g.1
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (SosStackCoverLocalKey g.1) := hcard
    _ = (axisDefectStackCoverSlots g.1).card * 3 := hkeycard
    _ ≤ (25 * g.1.support.ncard) * 3 := Nat.mul_le_mul_right 3 hslotcard
    _ = 75 * g.1.support.ncard := by omega

/-- Outer piece indices discard empty normal-and-slot slices. -/
def SosStackCoverActualOuterPieceIndex {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :=
  {i : SosStackCoverOuterOccurrence h C //
    (sosStackCoverOccurrenceTiles (Sum.inl i)).Nonempty}

noncomputable instance sosStackCoverActualOuterPieceIndexFintype {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Fintype (SosStackCoverActualOuterPieceIndex h C) := by
  classical
  exact Fintype.ofFinset
    (Finset.univ.filter fun i : SosStackCoverOuterOccurrence h C =>
      (sosStackCoverOccurrenceTiles (Sum.inl i)).Nonempty)
    (by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)

/-- Inner piece indices discard empty normal-and-slot slices. -/
def SosStackCoverActualInnerPieceIndex {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :=
  {i : SosStackCoverInnerOccurrence h C //
    (sosStackCoverOccurrenceTiles (Sum.inr i)).Nonempty}

noncomputable instance sosStackCoverActualInnerPieceIndexFintype {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Fintype (SosStackCoverActualInnerPieceIndex h C) := by
  classical
  exact Fintype.ofFinset
    (Finset.univ.filter fun i : SosStackCoverInnerOccurrence h C =>
      (sosStackCoverOccurrenceTiles (Sum.inr i)).Nonempty)
    (by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)

/-- The actual finite quotient piece type is the disjoint sum of nonempty outer and inner
normal-and-slot slices. -/
abbrev SosStackCoverActualPieceIndex {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :=
  SosStackCoverActualOuterPieceIndex h C ⊕ SosStackCoverActualInnerPieceIndex h C

noncomputable instance sosStackCoverActualPieceIndexFintype {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Fintype (SosStackCoverActualPieceIndex h C) := inferInstance

/-- Forget the nonempty-tile witness and recover the candidate index used to define the slices. -/
def sosStackCoverActualPieceCandidate {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverActualPieceIndex h C) : SosStackCoverPieceIndex h C :=
  match i with
  | Sum.inl a => Sum.inl a.1
  | Sum.inr g => Sum.inr g.1

private theorem sosStackCover_axisProjection_eq_of_faceOrbit_eq
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} (q r : Interface.OrientedReferenceFace)
    (he : Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i r.1.1) := by
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun x => x.1.1) he
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [Interface.interface_quotientPhysicalPeriods] at hmem
  rcases hperiod with ⟨p, hp⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change axisPlanePoint i q.1.1 - axisPlanePoint i r.1.1 ∈
    (axisPeriodMap n Θ₁ Θ₂ i).range
  refine ⟨p, ?_⟩
  change axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p) = _
  rw [hp]
  fin_cases i <;> ext <;> simp [axisPlanePoint]

private theorem sosStackCover_axisProjection_eq_of_physicalPeriod
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {c d : Cube}
    (hperiod : c - d ∈ physicalLattice n Θ₁ Θ₂) :
    (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i d) := by
  rcases hperiod with ⟨p, hp⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change axisPlanePoint i c - axisPlanePoint i d ∈
    (axisPeriodMap n Θ₁ Θ₂ i).range
  refine ⟨p, ?_⟩
  change axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p) = _
  rw [hp]
  exact (axisProjection i).map_sub c d

private theorem sosStackCover_nbhd2_mem_of_axisOrbit_eq {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (hD : D.Nonempty)
    {v w : Square}
    (horbit : (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk w)
    (hw : w ∈ nbhd2 (axisSupportLift i D)) :
    v ∈ nbhd2 (axisSupportLift i D) := by
  classical
  have hLift : (axisSupportLift i D).Nonempty := by
    obtain ⟨q, hq⟩ := hD
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
    simpa [hx] using hq
  obtain ⟨x, hx, hdist⟩ := sosStackCover_nbhd2_exists_dist hLift hw
  have hperiod : v - w ∈ (axisPeriodMap n Θ₁ Θ₂ i).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp horbit
  have hx' : x + (v - w) ∈ axisSupportLift i D := by
    change (QuotientAddGroup.mk (x + (v - w)) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
    have heq : (QuotientAddGroup.mk (x + (v - w)) : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk x := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hsub : x + (v - w) - x = v - w := by abel
      rw [hsub]
      exact hperiod
    rw [heq]
    exact hx
  have hv : v = w + (v - w) := by abel
  have hdist' : sqStarDist v (x + (v - w)) = sqStarDist w x := by
    rw [sqStarDist_eq_supDist, sqStarDist_eq_supDist]
    congr 1
    · congr 1
      change v.1 - (x.1 + (v.1 - w.1)) = w.1 - x.1
      abel
    · congr 1
      change v.2 - (x.2 + (v.2 - w.2)) = w.2 - x.2
      abel
  exact Interface.mem_nbhd2_of_sqStarDist_le hx'
    (by rw [hdist']; exact hdist)

/-- `axisReferenceFootprint` is constant on a physical face orbit: both transverse endpoints
move by the same period, while the lifted defect support is period invariant. -/
private theorem sosStackCover_axisReferenceFootprint_orbit_eq
    {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (σ : Cube → Bool)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (hD : D.Nonempty)
    (q r : Interface.OrientedReferenceFace)
    (horbit : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r)
    (hr : r ∈ Interface.orientedReferenceFaces σ)
    (hq : q ∈ Interface.axisReferenceFootprint i σ (nbhd2 (axisSupportLift i D))) :
    r ∈ Interface.axisReferenceFootprint i σ (nbhd2 (axisSupportLift i D)) := by
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun x => x.1.1) horbit
  have hphysical : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [Interface.interface_quotientPhysicalPeriods] at hmem
  have hnormal : q.1.2 = r.1.2 := congrArg (fun x => x.1.2) horbit
  have hbaseAxis := sosStackCover_axisProjection_eq_of_physicalPeriod (i := i) hphysical
  have hendphysical :
      (q.1.1 + TiltedIsing.unitVec q.1.2) -
        (r.1.1 + TiltedIsing.unitVec r.1.2) ∈ physicalLattice n Θ₁ Θ₂ := by
    simpa [hnormal, add_sub_add_right_eq_sub] using hphysical
  have hendAxis := sosStackCover_axisProjection_eq_of_physicalPeriod (i := i) hendphysical
  refine ⟨hr, ?_, ?_⟩
  · exact sosStackCover_nbhd2_mem_of_axisOrbit_eq D hD hbaseAxis.symm hq.2.1
  · exact sosStackCover_nbhd2_mem_of_axisOrbit_eq D hD hendAxis.symm hq.2.2

/-- Quotient outer-footprint multiplicity is bounded by the lifted 5-by-5 block argument.
The proof fixes one reference lift of the quotient tile and transports every incident defect
footprint to that lift (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverOuterFootprintTileMultiplicity_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) :
    (Finset.univ.filter fun a : Interface.HistoryOuterDefect h =>
      t ∈ sosStackCoverOuterFootprintTiles h a).card ≤ 25 := by
  classical
  let q : Interface.OrientedReferenceFace := Classical.choose t.property
  have hq := Classical.choose_spec t.property
  have hqRef : q ∈ Interface.orientedReferenceFaces φ.1 := hq.1
  have hqOrbit : Interface.quotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1 := hq.2
  let S := Finset.univ.filter fun a : Interface.HistoryOuterDefect h =>
    t ∈ sosStackCoverOuterFootprintTiles h a
  let f : ↥S → {d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1 //
      d ∈ axisDefectFootprintOverlapFamily h.outerDefects q} := fun x => by
    have ht := (Finset.mem_filter.mp x.property).2
    have hsource := (Finset.mem_filter.mp ht).2
    let r : Interface.OrientedReferenceFace := Classical.choose hsource
    have hsource' := Classical.choose_spec hsource
    have hrorbit : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q :=
      hsource'.2.trans hqOrbit.symm
    have hrFoot := hsource'.1
    change r ∈ Interface.axisReferenceFootprint 0 φ.1
      (nbhd2 (axisSupportLift 0 x.1.1.support)) at hrFoot
    have hqFoot := sosStackCover_axisReferenceFootprint_orbit_eq 0 φ.1
      x.1.1.support (h.outerSupportsNonempty x.1.1 x.1.2) r q hrorbit hqRef hrFoot
    refine ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, hqFoot⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have hval : (f x).1 = (f y).1 := congrArg (fun z => z.1) hxy
    exact hval
  have hcard : Fintype.card ↥S ≤
      Fintype.card {d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1 //
        d ∈ axisDefectFootprintOverlapFamily h.outerDefects q} :=
    Fintype.card_le_of_injective f hf
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card {d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1 //
        d ∈ axisDefectFootprintOverlapFamily h.outerDefects q} := hcard
    _ = (axisDefectFootprintOverlapFamily h.outerDefects q).card := by
      simp
    _ ≤ 25 := sosHistoryOuterFootprint_blockCount h q

/-- Quotient common-inner-footprint multiplicity has the corresponding 25 bound on the
intermediate HMSOS surface, transported to a fixed lift of the final-reference tile. -/
theorem sosStackCoverInnerFootprintTileMultiplicity_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) :
    (Finset.univ.filter fun g : Interface.HistoryInnerDefect h =>
      t ∈ sosStackCoverInnerFootprintTiles h g).card ≤ 25 := by
  classical
  let q : Interface.OrientedReferenceFace := Classical.choose t.property
  have hq := Classical.choose_spec t.property
  have hqRef : q ∈ Interface.orientedReferenceFaces φ.1 := hq.1
  have hqOrbit : Interface.quotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1 := hq.2
  obtain ⟨M, hM⟩ := h.intermediatePeriodic
  let S := Finset.univ.filter fun g : Interface.HistoryInnerDefect h =>
    t ∈ sosStackCoverInnerFootprintTiles h g
  let f : ↥S → {d : AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate //
      d ∈ axisDefectFootprintOverlapFamily h.innerDefects q} := fun x => by
    have ht := (Finset.mem_filter.mp x.property).2
    have hsource := (Finset.mem_filter.mp ht).2
    let r : Interface.OrientedReferenceFace := Classical.choose hsource
    have hsource' := Classical.choose_spec hsource
    have hrorbit : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q :=
      hsource'.2.trans hqOrbit.symm
    have hrInnerFoot := hsource'.1.1
    change r ∈ Interface.axisReferenceFootprint 1 h.intermediate
      (nbhd2 (axisSupportLift 1 x.1.1.support)) at hrInnerFoot
    have hrIntermediate : r ∈ Interface.orientedReferenceFaces h.intermediate :=
      hrInnerFoot.1
    have hqIntermediate : q ∈ Interface.orientedReferenceFaces h.intermediate :=
      (Interface.orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ M
        h.intermediate hM r q hrorbit).mp hrIntermediate
    have hrFoot := hrInnerFoot
    have hqFoot := sosStackCover_axisReferenceFootprint_orbit_eq 1 h.intermediate
      x.1.1.support (h.innerSupportsNonempty x.1.1 x.1.2)
      r q hrorbit hqIntermediate hrFoot
    refine ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, hqFoot⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have hval : (f x).1 = (f y).1 := congrArg (fun z => z.1) hxy
    exact hval
  have hcard : Fintype.card ↥S ≤
      Fintype.card {d : AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate //
        d ∈ axisDefectFootprintOverlapFamily h.innerDefects q} :=
    Fintype.card_le_of_injective f hf
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card {d : AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate //
        d ∈ axisDefectFootprintOverlapFamily h.innerDefects q} := hcard
    _ = (axisDefectFootprintOverlapFamily h.innerDefects q).card := by
      simp
    _ ≤ 25 := sosHistoryInnerFootprint_blockCount h q

/-- Construct the actual finite quotient incidence for one history component. -/
noncomputable def sosStackCoverCandidateIncidenceOfComponent {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverIncidence (SosStackCoverTile n Θ₁ Θ₂ φ)
      (Interface.HistoryOuterDefect h) (Interface.HistoryInnerDefect h)
      (SosStackCoverPieceIndex h C) where
  outerFootprint := sosStackCoverOuterFootprintTiles h
  innerFootprint := sosStackCoverInnerFootprintTiles h
  owner := sosStackCoverOccurrenceOwner
  piece := sosStackCoverOccurrenceTiles
  piece_subset := by
    intro i t ht
    cases i with
    | inl a =>
        rcases Finset.mem_filter.mp ht with ⟨_, ⟨q, hq, hqt⟩⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨q, hq.1, hqt⟩
    | inr g =>
        rcases Finset.mem_filter.mp ht with ⟨_, ⟨q, hq, hqt⟩⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨q, hq.1, hqt⟩
  owner_unique := by
    intro i j hij t hit hjt
    cases i with
    | inl a =>
        cases j with
        | inl b =>
          have hab : a.1.1 = b.1.1 := Sum.inl.inj hij
          rcases Finset.mem_filter.mp hit with ⟨_, ⟨q, hq, hqt⟩⟩
          rcases Finset.mem_filter.mp hjt with ⟨_, ⟨r, hr, hrt⟩⟩
          have hqr := hqt.trans hrt.symm
          have hnormal := congrArg (fun x : Interface.QuotientOrientedFace
            (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => x.1.2) hqr
          have hkind : a.1.2.2 = b.1.2.2 := by
            simpa [sosOuterPieceNormal] using hq.2.1.symm.trans
              (hnormal.trans hr.2.1)
          have hslot := sosStackCover_axisProjection_eq_of_faceOrbit_eq (i := 0) q r hqr
          have hslot' : a.1.2.1 = b.1.2.1 := hq.2.2.symm.trans
            (hslot.trans hr.2.2)
          apply congrArg Sum.inl
          apply Subtype.ext
          apply Prod.ext hab
          apply Prod.ext hslot' hkind
        | inr _ => cases hij
    | inr g =>
        cases j with
        | inl a => cases hij
        | inr k =>
          have hgk : g.1.1 = k.1.1 := Sum.inr.inj hij
          rcases Finset.mem_filter.mp hit with ⟨_, ⟨q, hq, hqt⟩⟩
          rcases Finset.mem_filter.mp hjt with ⟨_, ⟨r, hr, hrt⟩⟩
          have hqr := hqt.trans hrt.symm
          have hnormal := congrArg (fun x : Interface.QuotientOrientedFace
            (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => x.1.2) hqr
          have hkind : g.1.2.2 = k.1.2.2 := by
            have hmap := hq.2.1.symm.trans (hnormal.trans hr.2.1)
            exact sosInnerPieceNormal_injective hmap
          have hslot := sosStackCover_axisProjection_eq_of_faceOrbit_eq (i := 1) q r hqr
          have hslot' : g.1.2.1 = k.1.2.1 := hq.2.2.symm.trans
            (hslot.trans hr.2.2)
          apply congrArg Sum.inr
          apply Subtype.ext
          apply Prod.ext hgk
          apply Prod.ext hslot' hkind

/-- The finite quotient incidence for one carried component, with empty candidate slots
discarded. Each index is a nonempty normal-and-slot slice of the actual history footprint. The
face-level common-row property is proved by `sosStackCoverInnerFace_hasHmsosStraightRow`. -/
noncomputable def sosStackCoverIncidenceOfComponent {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverIncidence (SosStackCoverTile n Θ₁ Θ₂ φ)
      (Interface.HistoryOuterDefect h) (Interface.HistoryInnerDefect h)
      (SosStackCoverActualPieceIndex h C) := by
  classical
  let B := sosStackCoverCandidateIncidenceOfComponent h C
  exact {
    outerFootprint := B.outerFootprint
    innerFootprint := B.innerFootprint
    owner := fun i => B.owner (sosStackCoverActualPieceCandidate i)
    piece := fun i => B.piece (sosStackCoverActualPieceCandidate i)
    piece_subset := by
      intro i t ht
      exact B.piece_subset (sosStackCoverActualPieceCandidate i) ht
    owner_unique := by
      intro i j hij t hit hjt
      cases i with
      | inl a =>
          cases j with
          | inl b =>
              have hraw : B.owner (Sum.inl a.1) = B.owner (Sum.inl b.1) := by
                simpa [sosStackCoverActualPieceCandidate] using hij
              have hp : Sum.inl a.1 = Sum.inl b.1 :=
                B.owner_unique (Sum.inl a.1) (Sum.inl b.1) hraw t hit hjt
              exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hp))
          | inr b =>
              change (Sum.inl a.1.1.1 : Interface.HistoryDefect h) =
                Sum.inr b.1.1.1 at hij
              cases hij
      | inr a =>
          cases j with
          | inl b =>
              change (Sum.inr a.1.1.1 : Interface.HistoryDefect h) =
                Sum.inl b.1.1.1 at hij
              cases hij
          | inr b =>
              have hraw : B.owner (Sum.inr a.1) = B.owner (Sum.inr b.1) := by
                simpa [sosStackCoverActualPieceCandidate] using hij
              have hp : Sum.inr a.1 = Sum.inr b.1 :=
                B.owner_unique (Sum.inr a.1) (Sum.inr b.1) hraw t hit hjt
              exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hp))
  }

/-- Every face in an outer defect footprint has a candidate singleton or complete-wall slice
with its exact transverse quotient coordinate in the owner's 5-by-5 slots. This is the
coverage direction of the source's dot-and-wall decomposition (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverOuterFootprintTile_hasActualPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) (ha : Sum.inl a ∈ C.supp)
    (t : SosStackCoverTile n Θ₁ Θ₂ φ)
    (ht : t ∈ sosStackCoverOuterFootprintTiles h a) :
    ∃ i : SosStackCoverActualOuterPieceIndex h C,
      i.1.1.1 = a ∧ t ∈ sosStackCoverOccurrenceTiles (Sum.inl i.1) := by
  classical
  rcases Finset.mem_filter.mp ht with ⟨_, ⟨q, hq, hqt⟩⟩
  let v := axisPlanePoint 0 q.1.1
  have hv : v ∈ nbhd2 (axisSupportLift 0 a.1.support) := by
    change q ∈ Interface.axisReferenceFootprint 0 φ.1
      (nbhd2 (axisSupportLift 0 a.1.support)) at hq
    exact hq.2.1
  have hslot := axisDefectStackCoverSlot_mem_of_nbhd2 a.1
    (h.outerSupportsNonempty a.1 a.2) v hv
  let o : SosStackCoverOuterOccurrence h C :=
    ⟨(a, QuotientAddGroup.mk v, q.1.2), ⟨ha, hslot⟩⟩
  have hface : q ∈ sosStackCoverOccurrenceFaces (Sum.inl o) := by
    change q ∈ Interface.historyOuterFootprint h a ∧
      q.1.2 = sosOuterPieceNormal q.1.2 ∧
        (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
          QuotientAddGroup.mk v
    refine ⟨hq, ?_, ?_⟩
    · simp [sosOuterPieceNormal]
    · rfl
  have htile : t ∈ sosStackCoverOccurrenceTiles (Sum.inl o) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨q, hface, hqt⟩
  refine ⟨⟨o, ⟨t, htile⟩⟩, rfl, htile⟩

/-- Every common inner-footprint face has a candidate dot or wall-row slice with its exact
direction-one transverse quotient coordinate in the owner's 5-by-5 slots. -/
theorem sosStackCoverInnerFootprintTile_hasActualPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) (hg : Sum.inr g ∈ C.supp)
    (t : SosStackCoverTile n Θ₁ Θ₂ φ)
    (ht : t ∈ sosStackCoverInnerFootprintTiles h g) :
    ∃ i : SosStackCoverActualInnerPieceIndex h C,
      i.1.1.1 = g ∧ t ∈ sosStackCoverOccurrenceTiles (Sum.inr i.1) := by
  classical
  rcases Finset.mem_filter.mp ht with ⟨_, ⟨q, hq, hqt⟩⟩
  let v := axisPlanePoint 1 q.1.1
  have hv : v ∈ nbhd2 (axisSupportLift 1 g.1.support) := by
    have hqFoot : q ∈ Interface.historyInnerFootprint h g := hq.1
    change q ∈ Interface.axisReferenceFootprint 1 h.intermediate
      (nbhd2 (axisSupportLift 1 g.1.support)) at hqFoot
    exact hqFoot.2.1
  have hslot := axisDefectStackCoverSlot_mem_of_nbhd2 g.1
    (h.innerSupportsNonempty g.1 g.2) v hv
  let j : Fin 3 := q.1.2
  let k := sosInnerPieceNormal j
  have hk' : sosInnerPieceNormal (sosInnerPieceNormal j) = j := by
    exact sosInnerPieceNormal_involutive j
  have hk : sosInnerPieceNormal k = q.1.2 := by
    simpa [k, j] using hk'
  let o : SosStackCoverInnerOccurrence h C :=
    ⟨(g, QuotientAddGroup.mk v, k), ⟨hg, hslot⟩⟩
  have hface : q ∈ sosStackCoverOccurrenceFaces (Sum.inr o) := by
    change q ∈ (Interface.historyInnerFootprint h g ∩
      Interface.orientedReferenceFaces φ.1) ∧
      q.1.2 = sosInnerPieceNormal k ∧
        (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) =
          QuotientAddGroup.mk v
    exact ⟨hq, hk.symm, rfl⟩
  have htile : t ∈ sosStackCoverOccurrenceTiles (Sum.inr o) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨q, hface, hqt⟩
  refine ⟨⟨o, ⟨t, htile⟩⟩, rfl, htile⟩

/-- The actual nonempty outer normal-and-slot slices obey the local 75-per-support-square bound. -/
theorem sosStackCoverActualOuterPieceCount_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) :
    (Finset.univ.filter fun x : SosStackCoverActualOuterPieceIndex h C =>
      x.1.1.1 = a).card ≤ 75 * sosStackCoverComponentSupportSize h C (Sum.inl a) := by
  classical
  let S := Finset.univ.filter fun x : SosStackCoverActualOuterPieceIndex h C => x.1.1.1 = a
  by_cases ha : Sum.inl a ∈ C.supp
  · let f : ↥S → {o : SosStackCoverOuterOccurrence h C // o.1.1 = a} := fun x =>
      ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have heq : x.1.1 = y.1.1 :=
        congrArg (fun z : {o : SosStackCoverOuterOccurrence h C // o.1.1 = a} => z.1) hxy
      apply Subtype.ext
      apply Subtype.ext
      exact heq
    have hcard : Fintype.card ↥S ≤
        Fintype.card {o : SosStackCoverOuterOccurrence h C // o.1.1 = a} :=
      Fintype.card_le_of_injective f hf
    have hocc : Fintype.card {o : SosStackCoverOuterOccurrence h C // o.1.1 = a} ≤
        75 * a.1.support.ncard := by
      rw [sosStackCover_cardSubtypeEqFilter]
      exact sosStackCover_outerOccurrenceCount_le h C a
    calc
      S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card {o : SosStackCoverOuterOccurrence h C // o.1.1 = a} := hcard
      _ ≤ 75 * a.1.support.ncard := hocc
      _ = 75 * sosStackCoverComponentSupportSize h C (Sum.inl a) := by
        simp [sosStackCoverComponentSupportSize, ha]
  · have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hdef := (Finset.mem_filter.mp hx).2
      have hmem : Sum.inl a ∈ C.supp := by simpa [hdef] using x.1.2.1
      exact ha hmem
    simp [S, hS, sosStackCoverComponentSupportSize, ha]

/-- The actual nonempty inner normal-and-slot slices obey the same local bound. -/
theorem sosStackCoverActualInnerPieceCount_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) :
    (Finset.univ.filter fun x : SosStackCoverActualInnerPieceIndex h C =>
      x.1.1.1 = g).card ≤ 75 * sosStackCoverComponentSupportSize h C (Sum.inr g) := by
  classical
  let S := Finset.univ.filter fun x : SosStackCoverActualInnerPieceIndex h C => x.1.1.1 = g
  by_cases hg : Sum.inr g ∈ C.supp
  · let f : ↥S → {o : SosStackCoverInnerOccurrence h C // o.1.1 = g} := fun x =>
      ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have heq : x.1.1 = y.1.1 :=
        congrArg (fun z : {o : SosStackCoverInnerOccurrence h C // o.1.1 = g} => z.1) hxy
      apply Subtype.ext
      apply Subtype.ext
      exact heq
    have hcard : Fintype.card ↥S ≤
        Fintype.card {o : SosStackCoverInnerOccurrence h C // o.1.1 = g} :=
      Fintype.card_le_of_injective f hf
    have hocc : Fintype.card {o : SosStackCoverInnerOccurrence h C // o.1.1 = g} ≤
        75 * g.1.support.ncard := by
      rw [sosStackCover_cardSubtypeEqFilter]
      exact sosStackCover_innerOccurrenceCount_le h C g
    calc
      S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card {o : SosStackCoverInnerOccurrence h C // o.1.1 = g} := hcard
      _ ≤ 75 * g.1.support.ncard := hocc
      _ = 75 * sosStackCoverComponentSupportSize h C (Sum.inr g) := by
        simp [sosStackCoverComponentSupportSize, hg]
  · have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hdef := (Finset.mem_filter.mp hx).2
      have hmem : Sum.inr g ∈ C.supp := by simpa [hdef] using x.1.2.1
      exact hg hmem
    simp [S, hS, sosStackCoverComponentSupportSize, hg]

/-- The owner's local piece estimates transfer to the aggregator's disjoint-sum index: every
actual piece has exactly one outer or inner defect owner, and filtering by that owner recovers
the corresponding family count (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverActualPieceOwnerCount_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (d : Interface.HistoryDefect h) :
    (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
      (sosStackCoverIncidenceOfComponent h C).owner i = d).card ≤
        75 * sosStackCoverComponentSupportSize h C d := by
  classical
  let A := sosStackCoverIncidenceOfComponent h C
  cases d with
  | inl a =>
      let S := Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
        A.owner i = Sum.inl a
      let T := Finset.univ.filter fun o : SosStackCoverActualOuterPieceIndex h C =>
        o.1.1.1 = a
      let f : ↥S → {o : SosStackCoverActualOuterPieceIndex h C // o.1.1.1 = a} := by
        intro x
        cases x with
        | mk i hi =>
            cases i with
            | inl o =>
                refine ⟨o, ?_⟩
                have ho := (Finset.mem_filter.mp hi).2
                change A.owner (Sum.inl o) = Sum.inl a at ho
                change Sum.inl o.1.1.1 = Sum.inl a at ho
                exact Sum.inl.inj ho
            | inr g =>
                have hg := (Finset.mem_filter.mp hi).2
                change A.owner (Sum.inr g) = Sum.inl a at hg
                change Sum.inr g.1.1.1 = Sum.inl a at hg
                cases hg
      have hf : Function.Injective f := by
        intro x y hxy
        rcases x with ⟨ix, hx⟩
        rcases y with ⟨iy, hy⟩
        cases ix with
        | inl o =>
            cases iy with
            | inl p =>
                have hval : (f ⟨Sum.inl o, hx⟩).1 = (f ⟨Sum.inl p, hy⟩).1 :=
                  congrArg Subtype.val hxy
                change o = p at hval
                apply Subtype.ext
                exact congrArg Sum.inl hval
            | inr g =>
                have hown := (Finset.mem_filter.mp hy).2
                change A.owner (Sum.inr g) = Sum.inl a at hown
                change Sum.inr g.1.1.1 = Sum.inl a at hown
                cases hown
        | inr g =>
            have hown := (Finset.mem_filter.mp hx).2
            change A.owner (Sum.inr g) = Sum.inl a at hown
            change Sum.inr g.1.1.1 = Sum.inl a at hown
            cases hown
      have hcard : Fintype.card ↥S ≤
          Fintype.card {o : SosStackCoverActualOuterPieceIndex h C // o.1.1.1 = a} :=
        Fintype.card_le_of_injective f hf
      have hT : Fintype.card {o : SosStackCoverActualOuterPieceIndex h C // o.1.1.1 = a} ≤
          75 * sosStackCoverComponentSupportSize h C (Sum.inl a) := by
        rw [sosStackCover_cardSubtypeEqFilter]
        exact sosStackCoverActualOuterPieceCount_le h C a
      calc
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
            (sosStackCoverIncidenceOfComponent h C).owner i = Sum.inl a).card = S.card := rfl
        _ = Fintype.card ↥S := (Fintype.card_coe S).symm
        _ ≤ Fintype.card {o : SosStackCoverActualOuterPieceIndex h C // o.1.1.1 = a} := hcard
        _ ≤ 75 * sosStackCoverComponentSupportSize h C (Sum.inl a) := hT
  | inr g =>
      let S := Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
        A.owner i = Sum.inr g
      let T := Finset.univ.filter fun o : SosStackCoverActualInnerPieceIndex h C =>
        o.1.1.1 = g
      let f : ↥S → {o : SosStackCoverActualInnerPieceIndex h C // o.1.1.1 = g} := by
        intro x
        cases x with
        | mk i hi =>
            cases i with
            | inl o =>
                have ho := (Finset.mem_filter.mp hi).2
                change A.owner (Sum.inl o) = Sum.inr g at ho
                change Sum.inl o.1.1.1 = Sum.inr g at ho
                cases ho
            | inr o =>
                refine ⟨o, ?_⟩
                have ho := (Finset.mem_filter.mp hi).2
                change A.owner (Sum.inr o) = Sum.inr g at ho
                change Sum.inr o.1.1.1 = Sum.inr g at ho
                exact Sum.inr.inj ho
      have hf : Function.Injective f := by
        intro x y hxy
        rcases x with ⟨ix, hx⟩
        rcases y with ⟨iy, hy⟩
        cases ix with
        | inl o =>
            have hown := (Finset.mem_filter.mp hx).2
            change A.owner (Sum.inl o) = Sum.inr g at hown
            change Sum.inl o.1.1.1 = Sum.inr g at hown
            cases hown
        | inr o =>
            cases iy with
            | inl a =>
                have hown := (Finset.mem_filter.mp hy).2
                change A.owner (Sum.inl a) = Sum.inr g at hown
                change Sum.inl a.1.1.1 = Sum.inr g at hown
                cases hown
            | inr p =>
                have hval : (f ⟨Sum.inr o, hx⟩).1 = (f ⟨Sum.inr p, hy⟩).1 :=
                  congrArg Subtype.val hxy
                change o = p at hval
                apply Subtype.ext
                exact congrArg Sum.inr hval
      have hcard : Fintype.card ↥S ≤
          Fintype.card {o : SosStackCoverActualInnerPieceIndex h C // o.1.1.1 = g} :=
        Fintype.card_le_of_injective f hf
      have hT : Fintype.card {o : SosStackCoverActualInnerPieceIndex h C // o.1.1.1 = g} ≤
          75 * sosStackCoverComponentSupportSize h C (Sum.inr g) := by
        rw [sosStackCover_cardSubtypeEqFilter]
        exact sosStackCoverActualInnerPieceCount_le h C g
      calc
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
            (sosStackCoverIncidenceOfComponent h C).owner i = Sum.inr g).card = S.card := rfl
        _ = Fintype.card ↥S := (Fintype.card_coe S).symm
        _ ≤ Fintype.card {o : SosStackCoverActualInnerPieceIndex h C // o.1.1.1 = g} := hcard
        _ ≤ 75 * sosStackCoverComponentSupportSize h C (Sum.inr g) := hT

/-- The cover count and fifty-fold quotient multiplicity for the constructed finite incidence.
The only energy input is the quotient-energy identity for each carried defect; the local
piece and two footprint bounds are derived above (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCover_coverCountMultiplicity_of_quotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hOuterIdentity : ∀ a : Interface.HistoryOuterDefect h,
      AxisDefectQuotientEnergyIdentity a.1)
    (hInnerIdentity : ∀ g : Interface.HistoryInnerDefect h,
      AxisDefectQuotientEnergyIdentity g.1) :
    (Fintype.card (SosStackCoverActualPieceIndex h C) : ℝ) ≤
        75 * sosComponentTotalExcess h C ∧
      ∀ t : SosStackCoverTile n Θ₁ Θ₂ φ,
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          t ∈ (sosStackCoverIncidenceOfComponent h C).piece i).card ≤ 50 := by
  classical
  let A := sosStackCoverIncidenceOfComponent h C
  have hpieces : ∀ d : Interface.HistoryDefect h,
      (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
        A.owner i = d).card ≤ 75 * sosStackCoverComponentSupportSize h C d := by
    intro d
    simpa [A] using sosStackCoverActualPieceOwnerCount_le h C d
  have hout : ∀ t : SosStackCoverTile n Θ₁ Θ₂ φ,
      (Finset.univ.filter fun a : Interface.HistoryOuterDefect h =>
        t ∈ A.outerFootprint a).card ≤ 25 := by
    intro t
    simpa [A, sosStackCoverIncidenceOfComponent,
      sosStackCoverCandidateIncidenceOfComponent] using
      sosStackCoverOuterFootprintTileMultiplicity_le h t
  have hin : ∀ t : SosStackCoverTile n Θ₁ Θ₂ φ,
      (Finset.univ.filter fun g : Interface.HistoryInnerDefect h =>
        t ∈ A.innerFootprint g).card ≤ 25 := by
    intro t
    simpa [A, sosStackCoverIncidenceOfComponent,
      sosStackCoverCandidateIncidenceOfComponent] using
      sosStackCoverInnerFootprintTileMultiplicity_le h t
  exact sosStackCover_coverCountMultiplicity_of_componentIncidence_and_quotientEnergy
    h C A hOuterIdentity hInnerIdentity hpieces hout hin

/-- The unconditional count and multiplicity step for the actual quotient cover of one carried
history component. The outer defects use the direction-zero bond reindexing and the inner defects
use direction one (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; quotient carrier ). -/
theorem sosStackCover_coverCountMultiplicity
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    (Fintype.card (SosStackCoverActualPieceIndex h C) : ℝ) ≤
        75 * sosComponentTotalExcess h C ∧
      ∀ t : SosStackCoverTile n Θ₁ Θ₂ φ,
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          t ∈ (sosStackCoverIncidenceOfComponent h C).piece i).card ≤ 50 := by
  exact sosStackCover_coverCountMultiplicity_of_quotientEnergy h C
    (fun a => axisDefectQuotientEnergyIdentity_axisZero a.1)
    (fun g => axisDefectQuotientEnergyIdentity_axisOne g.1)
/-!
## `sosStackCoverActualPieceOwnerCount_le`

```lean
theorem sosStackCoverActualPieceOwnerCount_le {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent)
 (d: Interface.HistoryDefect h):
 (Finset.univ.filter fun i: SosStackCoverActualPieceIndex h C =>
 (sosStackCoverIncidenceOfComponent h C).owner i = d).card ≤
 75 * sosStackCoverComponentSupportSize h C d
```

* `h`, `C`, and `d` are the history, its overlap-graph component, and a defect owner.
* The conclusion bounds the number of actual disjoint-sum pieces owned by `d` by 75 times the
 component-restricted support size of `d`. This is unconditional and derives the outer and inner
 owner cases from the carried occurrence bounds.

## `sosStackCover_coverCountMultiplicity_of_quotientEnergy`

```lean
theorem sosStackCover_coverCountMultiplicity_of_quotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent)
 (hOuterIdentity: ∀ a: Interface.HistoryOuterDefect h,
 AxisDefectQuotientEnergyIdentity a.1)
 (hInnerIdentity: ∀ g: Interface.HistoryInnerDefect h,
 AxisDefectQuotientEnergyIdentity g.1):
 (Fintype.card (SosStackCoverActualPieceIndex h C): ℝ) ≤
 75 * sosComponentTotalExcess h C ∧
 ∀ t: SosStackCoverTile n Θ₁ Θ₂ φ,
 (Finset.univ.filter fun i: SosStackCoverActualPieceIndex h C =>
 t ∈ (sosStackCoverIncidenceOfComponent h C).piece i).card ≤ 50
```

* `h` and `C` are the carried history and component.
* `hOuterIdentity` and `hInnerIdentity` are exactly the quotient-energy identity on every
 carried outer defect and every carried inner defect; these are the only additional hypotheses.
* The first conclusion clause is the 75-per-total-component-excess count.
* The second conclusion clause bounds the number of piece incidences over each quotient tile by
 50. The local piece and two footprint bounds are proved before this declaration.

This helper keeps the per-defect identities explicit for reuse. The unconditional source step
below supplies those identities from the axis-to-Ising bridge.

## `sosStackCover_coverCountMultiplicity`

```lean
theorem sosStackCover_coverCountMultiplicity
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent):
 (Fintype.card (SosStackCoverActualPieceIndex h C): ℝ) ≤
 75 * sosComponentTotalExcess h C ∧
 ∀ t: SosStackCoverTile n Θ₁ Θ₂ φ,
 (Finset.univ.filter fun i: SosStackCoverActualPieceIndex h C =>
 t ∈ (sosStackCoverIncidenceOfComponent h C).piece i).card ≤ 50
```

* `h` is the carried two-step history; `C` is one connected component of its overlap graph.
* The finite index is the history-determined family of nonempty outer and inner singleton or
 straight-row incidences constructed earlier in this module.
* The first conclusion is the 75-per-component-excess piece bound from the proof of Lemma 3.20 [`lem:sos-stack-cover`].
* The universally quantified `t` ranges over final-reference quotient tiles; the second
 conclusion is the at-most-50 multiplicity bound from the proof of Lemma 3.20 [`lem:sos-stack-cover`].
* There are no quotient-energy premises: the outer and inner identity clauses are supplied by
 `axisDefectQuotientEnergyIdentity_axisZero` and `axisDefectQuotientEnergyIdentity_axisOne`.
-/
end

end TiltedIsing.Impl.Sos
