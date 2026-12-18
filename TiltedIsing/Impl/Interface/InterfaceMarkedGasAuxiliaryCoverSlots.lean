-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
import TiltedIsing.Impl.Interface.InterfaceThirdStageDefects

/-! # Two-square cover incidences on the matching's own cylinder -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)

private theorem mem_footprintSquareBlock_sub_iff (v x : Square) :
    x - v ∈ footprintSquareBlock 0 ↔ x ∈ footprintSquareBlock v := by
  simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero]
  omega

/-- The slots in the two-square neighbourhood, counted once even when distinct offsets
coincide in the transverse quotient. -/
def cylCoverSlots (D : Finset (CylAxisSquareTorus P i)) :
    Finset (CylAxisSquareTorus P i) :=
  D.biUnion fun q => (footprintSquareBlock 0).image fun v =>
    q + (QuotientAddGroup.mk v : CylAxisSquareTorus P i)

theorem cylCoverSlots_card_le (D : Finset (CylAxisSquareTorus P i)) :
    (cylCoverSlots P i D).card ≤ 25 * D.card := by
  unfold cylCoverSlots
  calc
    _ ≤ ∑ q ∈ D, ((footprintSquareBlock 0).image fun v =>
        q + (QuotientAddGroup.mk v : CylAxisSquareTorus P i)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ D, 25 := Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le.trans_eq (footprintSquareBlock_card 0)
    _ = _ := by simp [mul_comm]

/-- The slots represent exactly the lifted radius-two neighbourhood, including across
transverse seams of short auxiliary tori. -/
theorem mk_mem_cylCoverSlots_iff (D : Finset (CylAxisSquareTorus P i)) (v : Square) :
    (QuotientAddGroup.mk v : CylAxisSquareTorus P i) ∈ cylCoverSlots P i D ↔
      v ∈ nbhd2 (cylAxisSupportLift P i (D : Set _)) := by
  let q := QuotientAddGroup.mk' (CylAxisPeriods P i)
  change q v ∈ cylCoverSlots P i D ↔ _
  simp only [cylCoverSlots, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, w, hw, hv⟩
    change d + q w = q v at hv
    have hx : q (v - w) ∈ D := by
      rwa [map_sub, ← hv, add_sub_cancel_right]
    apply mem_nbhd2_of_sqStarDist_le (show v - w ∈ cylAxisSupportLift P i (D : Set _) from hx)
    apply sqStarDist_le_of_mem_block
    apply (mem_footprintSquareBlock_sub_iff v (v - w)).mp
    simpa only [sub_sub_cancel_left, mem_footprintSquareBlock_sub_iff] using
      (show -w ∈ footprintSquareBlock 0 by
        simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def,
          Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at hw ⊢
        omega)
  · intro hv
    have hne : (cylAxisSupportLift P i (D : Set _)).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn] at hv
      change sInf ((fun y : Square => (sqStarDist v y : WithTop ℕ)) '' (∅ : Set Square)) ≤ 2 at hv
      simp at hv
    obtain ⟨x, hx, hd⟩ := nbhd2_exists_dist hne hv
    have hblock := mem_block_of_sqStarDist_le v x hd
    have hw : v - x ∈ footprintSquareBlock 0 := by
      have h := (mem_footprintSquareBlock_sub_iff v x).mpr hblock
      simpa only [neg_sub] using (show -(x - v) ∈ footprintSquareBlock 0 by
        simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def,
          Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h ⊢
        omega)
    exact ⟨q x, hx, v - x, hw, by
      change q x + q (v - x) = q v
      rw [map_sub]
      abel⟩

variable {P i}

/-- The block bound for a family of actual cylinder defects. The injection lands
in the quotient image of one planar block, so wrapping can only reduce the bound. -/
theorem cylAxisDefect_nbhd2_blockCount {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty) (v : Square) :
    (F.filter fun d => v ∈ nbhd2 (cylAxisSupportLift P i d.support)).card ≤ 25 := by
  let A := F.filter fun d => v ∈ nbhd2 (cylAxisSupportLift P i d.support)
  let q := QuotientAddGroup.mk' (CylAxisPeriods P i)
  let block := (footprintSquareBlock v).image q
  have hx (d : ↥A) : ∃ x ∈ cylAxisSupportLift P i d.val.support, sqStarDist v x ≤ 2 := by
    obtain ⟨a, ha⟩ := hFne d.val (Finset.mem_filter.mp d.property).1
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact nbhd2_exists_dist ⟨x, ha⟩ (Finset.mem_filter.mp d.property).2
  let f (d : ↥A) : ↥block :=
    ⟨q (Classical.choose (hx d)), Finset.mem_image_of_mem q
      (mem_block_of_sqStarDist_le v _ (Classical.choose_spec (hx d)).2)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    exact hF a.val (Finset.mem_filter.mp a.property).1 b.val (Finset.mem_filter.mp b.property).1
      hne _ (Classical.choose_spec (hx a)).1 _ (Classical.choose_spec (hx b)).1
      (Or.inl (congrArg Subtype.val hab))
  calc
    A.card = Fintype.card ↥A := (Fintype.card_coe A).symm
    _ ≤ Fintype.card ↥block := Fintype.card_le_of_injective f hf
    _ = block.card := Fintype.card_coe block
    _ ≤ (footprintSquareBlock v).card := Finset.card_image_le
    _ = 25 := footprintSquareBlock_card v

/-- The actual third-stage supports incident to a given square satisfy the same bound
in every sector (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). An inactive third stage has no incidences. -/
theorem auxiliaryHistory_vertical_nbhd2_blockCount {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (v : Square) :
    (X.history.verticalDefects.filter fun d =>
      v ∈ nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support)).card ≤ 25 :=
  cylAxisDefect_nbhd2_blockCount X.history.verticalDefects X.history.verticalSeparated
    X.history.verticalNonempty v

end
end TiltedIsing.Impl.Interface
