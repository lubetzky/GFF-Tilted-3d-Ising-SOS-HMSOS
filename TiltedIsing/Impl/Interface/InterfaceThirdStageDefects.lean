-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceThirdStageCover
public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
public import TiltedIsing.Impl.Interface.InterfacePerturbedMixedEnvelopes

/-! # The third-stage cover of the footprints of a family of vertical defects

See the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`].  The two-square neighborhood `N = nbhd2 (axisSupportLift 2 D)`
of the support `D` of a vertical defect is the full preimage of the slot set
`axisDefectStackCoverSlots`, so the cover of `InterfaceThirdStageCover` applies to the footprint
`F_δ` of the defect: at most `75 |D|` pieces (at most `38` times the third-stage excess,
`interfacePerturbedMixedEnvelopes_verticalDefectPieceBound`), and a tile lies in the footprints of at
most `25` separated defects (the `5 × 5` block argument; the block count is reproved here because
`axisDefectFootprint_blockCount` is stated for footprints on the defect's own surface, while the
third-stage footprints live on the final reference).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

theorem nbhd2_exists_dist {D : Set Square} {v : Square} (hD : D.Nonempty) (hv : v ∈ nbhd2 D) :
    ∃ x ∈ D, sqStarDist v x ≤ 2 := by
  change sInf ((fun y => (sqStarDist v y : WithTop ℕ)) '' D) ≤ 2 at hv
  obtain ⟨x, hx, hmin⟩ := csInf_mem (hD.image fun y => (sqStarDist v y : WithTop ℕ))
  refine ⟨x, hx, ?_⟩
  rw [← hmin] at hv
  exact WithTop.coe_le_coe.mp hv

theorem mem_block_of_sqStarDist_le (v x : Square) (h : sqStarDist v x ≤ 2) :
    x ∈ footprintSquareBlock v := by
  have hsup : max (Int.natAbs (v.1 - x.1)) (Int.natAbs (v.2 - x.2)) ≤ 2 := by
    simpa [sqStarDist_eq_supDist] using h
  have hx₁ : Int.natAbs (v.1 - x.1) ≤ 2 := le_trans (le_max_left _ _) hsup
  have hx₂ : Int.natAbs (v.2 - x.2) ≤ 2 := le_trans (le_max_right _ _) hsup
  have hs₁ : (v.1 - x.1) ^ 2 ≤ 4 := by
    have hNat : Int.natAbs (v.1 - x.1) ≤ Int.natAbs (2 : ℤ) := by simpa using hx₁
    simpa using (Int.natAbs_le_iff_sq_le).mp hNat
  have hs₂ : (v.2 - x.2) ^ 2 ≤ 4 := by
    have hNat : Int.natAbs (v.2 - x.2) ≤ Int.natAbs (2 : ℤ) := by simpa using hx₂
    simpa using (Int.natAbs_le_iff_sq_le).mp hNat
  simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]
  constructor <;> constructor <;> nlinarith

theorem sqStarDist_le_of_mem_block (v x : Square) (h : x ∈ footprintSquareBlock v) :
    sqStarDist v x ≤ 2 := by
  simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def] at h
  rw [sqStarDist_eq_supDist]
  apply max_le <;> omega

/-- The block count: at most `25` separated nonempty axis defects have a given square in the
radius-two neighborhood of their (lifted) supports. -/
theorem axisDefect_nbhd2_blockCount {S : Cube → Bool} {i : Fin 3}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i S)) (hF : AxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty) (v : Square) :
    (F.filter fun d => v ∈ nbhd2 (axisSupportLift i d.support)).card ≤ 25 := by
  let A := F.filter fun d => v ∈ nbhd2 (axisSupportLift i d.support)
  let blockQ := (footprintSquareBlock v).image
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
  have hliftNonempty (d : AxisTorusDefect n Θ₁ Θ₂ i S) (hd : d ∈ F) :
      (axisSupportLift i d.support).Nonempty := by
    obtain ⟨r, hr⟩ := hFne d hd
    obtain ⟨x, hx⟩ := Quotient.exists_rep r
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
    simpa only [hx] using hr
  have hxExists (d : ↥A) :
      ∃ x ∈ axisSupportLift i d.val.support, sqStarDist v x ≤ 2 :=
    nbhd2_exists_dist (hliftNonempty d.val (Finset.mem_filter.mp d.property).1)
      (Finset.mem_filter.mp d.property).2
  let xLift (d : ↥A) : Square := Classical.choose (hxExists d)
  have hxLift (d : ↥A) :
      xLift d ∈ axisSupportLift i d.val.support ∧ sqStarDist v (xLift d) ≤ 2 :=
    Classical.choose_spec (hxExists d)
  let f : ↥A → {r : AxisSquareTorus n Θ₁ Θ₂ i // r ∈ blockQ} := fun d =>
    ⟨QuotientAddGroup.mk (xLift d), Finset.mem_image.mpr
      ⟨xLift d, mem_block_of_sqStarDist_le v (xLift d) (hxLift d).2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hclass :
        (QuotientAddGroup.mk (xLift a) : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk (xLift b) := congrArg Subtype.val hab
    exact hF a.val (Finset.mem_filter.mp a.property).1
      b.val (Finset.mem_filter.mp b.property).1 hne
      (QuotientAddGroup.mk (xLift a)) (hxLift a).1
      (QuotientAddGroup.mk (xLift b)) (hxLift b).1 (Or.inl hclass)
  have hcard : Fintype.card ↥A ≤ Fintype.card {r : AxisSquareTorus n Θ₁ Θ₂ i // r ∈ blockQ} :=
    Fintype.card_le_of_injective f hf
  calc
    A.card = Fintype.card ↥A := by simp [A]
    _ ≤ Fintype.card {r : AxisSquareTorus n Θ₁ Θ₂ i // r ∈ blockQ} := hcard
    _ = blockQ.card := Fintype.card_coe blockQ
    _ ≤ (footprintSquareBlock v).card := Finset.card_image_le
    _ = 25 := footprintSquareBlock_card v

/-- The two-square neighborhood of a nonempty support is the full preimage of its slot set. -/
theorem nbhd2_axisSupportLift_eq_slotRegion {S : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S) (hne : d.support.Nonempty) :
    nbhd2 (axisSupportLift 2 d.support) = thirdSlotRegion (axisDefectStackCoverSlots d) := by
  ext v
  constructor
  · intro hv
    exact axisDefectStackCoverSlot_mem_of_nbhd2 d hne v hv
  · intro hv
    change (QuotientAddGroup.mk v : VSlot n Θ₁ Θ₂) ∈ axisDefectStackCoverSlots d at hv
    unfold axisDefectStackCoverSlots at hv
    simp only [Finset.mem_biUnion, Finset.mem_image] at hv
    obtain ⟨u, hu, y, hy, hyv⟩ := hv
    have huS : u ∈ d.support := (Set.Finite.mem_toFinset _).mp hu
    have hvy : v - y ∈ (axisPeriodMap n Θ₁ Θ₂ 2).range :=
      QuotientAddGroup.eq_iff_sub_mem.mp hyv.symm
    set r := sosStackCoverAxisRepresentative u with hr
    have hru : (QuotientAddGroup.mk r : VSlot n Θ₁ Θ₂) = u :=
      Classical.choose_spec (Quotient.exists_rep u)
    let z : Square := r + (v - y)
    have hzmk : (QuotientAddGroup.mk z : VSlot n Θ₁ Θ₂) = u := by
      rw [← hru]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have : z - r = v - y := by simp [z]
      rw [this]; exact hvy
    have hz : z ∈ axisSupportLift 2 d.support := by
      change (QuotientAddGroup.mk z : VSlot n Θ₁ Θ₂) ∈ d.support
      rw [hzmk]; exact huS
    apply mem_nbhd2_of_sqStarDist_le hz
    have hdist : sqStarDist r y ≤ 2 := sqStarDist_le_of_mem_block r y hy
    rw [sqStarDist_eq_supDist] at hdist ⊢
    have h1 : v.1 - z.1 = y.1 - r.1 := by simp only [z, Prod.fst_add, Prod.fst_sub]; ring
    have h2 : v.2 - z.2 = y.2 - r.2 := by simp only [z, Prod.snd_add, Prod.snd_sub]; ring
    have e1 : (y.1 - r.1).natAbs = (r.1 - y.1).natAbs := by rw [← neg_sub, Int.natAbs_neg]
    have e2 : (y.2 - r.2).natAbs = (r.2 - y.2).natAbs := by rw [← neg_sub, Int.natAbs_neg]
    rw [h1, h2, e1, e2]
    exact hdist

section Reference

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂}

theorem mk_axisPlanePoint_add_period {c γ : Cube} (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) :
    (QuotientAddGroup.mk (axisPlanePoint 2 (c + γ)) : VSlot n Θ₁ Θ₂) =
      QuotientAddGroup.mk (axisPlanePoint 2 c) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have : axisPlanePoint 2 (c + γ) - axisPlanePoint 2 c = (γ.1, γ.2.1) := by
    ext <;> simp [axisPlanePoint_two]
  rw [this]
  exact physicalLattice_horizontal_mem_range hγ

/-- Membership of a reference face in the footprint over a slot region depends only on its
quotient tile. -/
theorem mem_thirdFootprint_of_tile_eq (hφ : IsMonotoneSurface φ.1)
    {Sl : Finset (VSlot n Θ₁ Θ₂)} {q r : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces φ.1) (hr : r ∈ orientedReferenceFaces φ.1)
    (ht : faceTile n Θ₁ Θ₂ q = faceTile n Θ₁ Θ₂ r)
    (hqF : q ∈ axisReferenceFootprint 2 φ.1 (thirdSlotRegion Sl)) :
    r ∈ axisReferenceFootprint 2 φ.1 (thirdSlotRegion Sl) := by
  obtain ⟨γ, hγ, hc, hj⟩ := (faceTile_eq_iff hφ hq hr).mp ht
  obtain ⟨-, h1, h2⟩ := hqF
  refine ⟨hr, ?_, ?_⟩
  · have e := mk_axisPlanePoint_add_period (c := r.1.1) hγ
    rw [← hc] at e
    change (QuotientAddGroup.mk (axisPlanePoint 2 r.1.1) : VSlot n Θ₁ Θ₂) ∈ Sl
    rw [← e]; exact h1
  · have e := mk_axisPlanePoint_add_period (c := r.1.1 + TiltedIsing.unitVec r.1.2) hγ
    have hc' : q.1.1 + TiltedIsing.unitVec q.1.2 =
        r.1.1 + TiltedIsing.unitVec r.1.2 + γ := by rw [hc, hj]; abel
    rw [← hc'] at e
    change (QuotientAddGroup.mk (axisPlanePoint 2 (r.1.1 + TiltedIsing.unitVec r.1.2)) :
      VSlot n Θ₁ Θ₂) ∈ Sl
    rw [← e]; exact h2

/-- The cover of the third-stage footprint of one vertical defect over the final reference. -/
theorem vertical_footprint_tiles (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    {S : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 2 S) (hne : d.support.Nonempty) :
    faceTile n Θ₁ Θ₂ '' axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) =
      ⋃ p ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d),
        (projectedPieceTiles n Θ₁ Θ₂ p : Set _) := by
  rw [nbhd2_axisSupportLift_eq_slotRegion d hne]
  exact thirdStagePieces_tiles hφ hG _

/-- At most `75 |D|` pieces cover the footprint of a vertical defect with support `D`. -/
theorem thirdStagePieces_card_le_support (σ : Cube → Bool) {S : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S) :
    (thirdStagePieces σ (axisDefectStackCoverSlots d)).card ≤ 75 * d.support.ncard := by
  have h1 := thirdStagePieces_card_le σ (axisDefectStackCoverSlots d)
  have h2 := axisDefectStackCoverSlots_card_le d
  omega

/-- A tile lies in the footprints of at most `25` defects of a separated nonempty family. -/
theorem vertical_tile_defect_count_le (hφ : IsMonotoneSurface φ.1) {S : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 S)) (hF : AxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty) (t : PeriodicTile n Θ₁ Θ₂) :
    (F.filter fun d => t ∈ faceTile n Θ₁ Θ₂ ''
      axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support))).card ≤ 25 := by
  by_cases hex : ∃ d ∈ F, t ∈ faceTile n Θ₁ Θ₂ ''
      axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support))
  · obtain ⟨d₀, hd₀, q₀, hq₀, hq₀t⟩ := hex
    set v := axisPlanePoint 2 q₀.1.1 with hv
    refine le_trans (Finset.card_le_card ?_) (axisDefect_nbhd2_blockCount F hF hFne v)
    intro d hd
    obtain ⟨hdF, q, hq, hqt⟩ := Finset.mem_filter.mp hd
    rw [Finset.mem_filter]
    refine ⟨hdF, ?_⟩
    have hq' := hq
    rw [nbhd2_axisSupportLift_eq_slotRegion d (hFne d hdF)] at hq'
    have hq₀' := hq₀
    rw [nbhd2_axisSupportLift_eq_slotRegion d₀ (hFne d₀ hd₀)] at hq₀'
    have := mem_thirdFootprint_of_tile_eq hφ hq'.1 hq₀'.1 (hqt.trans hq₀t.symm) hq'
    rw [nbhd2_axisSupportLift_eq_slotRegion d (hFne d hdF)]
    exact this.2.1
  · have : (F.filter fun d => t ∈ faceTile n Θ₁ Θ₂ ''
        axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d hd hmem
      exact hex ⟨d, hd, hmem⟩
    rw [this]; simp

end Reference

end
end TiltedIsing.Impl.Interface
end
