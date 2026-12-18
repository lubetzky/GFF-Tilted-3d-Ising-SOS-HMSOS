-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorLowerPieces
public import TiltedIsing.Impl.Interface.InterfaceFamilySwapWallLength

/-! # Third-stage wall rows under diagonal reanchoring

The wall indexed by a copied vertical support has the same quotient tiles,
length, and oriented row class after a common diagonal lift displacement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem chartVerticalNeighbor_add (x y : Square) (j : Fin 2) :
    verticalNeighbor (x + y) j = verticalNeighbor x j + y := by
  fin_cases j <;> ext <;> simp [verticalNeighbor, Prod.add_def] <;> ring

/-- On the covering plane, the diagonal translation preserves the
literal wall row indexed by the translated column. -/
theorem verticalWallRow_diagonalTranslate (σ : Cube → Bool) (he : HasFiberEnds 2 σ)
    (K : ℤ) (x : Square) (w : Fin 2) :
    verticalWallRow (sosMixedLiftTranslateConfiguration K σ) (x + (K, K)) w =
      verticalWallRow σ x w := by
  have hh (y : Square) : TiltedIsing.columnHeight (sosMixedLiftTranslateConfiguration K σ)
      (y + (K, K)) = TiltedIsing.columnHeight σ y + K := by
    rw [sosMixedLiftTranslateColumnHeight K he]
    simp
  unfold verticalWallRow
  rw [chartVerticalNeighbor_add, hh, hh]
  have h₁ : (x + (K, K)).1 - (TiltedIsing.columnHeight σ x + K) =
      x.1 - TiltedIsing.columnHeight σ x := by simp only [Prod.fst_add]; ring
  have h₂ : (x + (K, K)).2 - (TiltedIsing.columnHeight σ x + K) =
      x.2 - TiltedIsing.columnHeight σ x := by simp only [Prod.snd_add]; ring
  rw [h₁, h₂, add_sub_add_right_eq_sub]

private theorem chartThirdValid_diagonalTranslate
    {n a b : ℕ+} (S : Finset (VSlot n a b)) (K : ℤ) (i : VSlot n a b × Fin 3) :
    ThirdValid (S.image (sosMixedAxisQuotientTranslate 2 K))
      (sosMixedAxisQuotientTranslate 2 K i.1, i.2) ↔ ThirdValid S i := by
  let q := QuotientAddGroup.mk' (axisPeriodMap n a b 2).range
  let e := sosMixedAxisQuotientTranslate_equiv (n := n) (Θ₁ := a) (Θ₂ := b) 2 K
  have hm (s : VSlot n a b) :
      sosMixedAxisQuotientTranslate 2 K s ∈ S.image (sosMixedAxisQuotientTranslate 2 K) ↔ s ∈ S := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => e.injective h ▸ ht, fun hs => ⟨s, hs, rfl⟩⟩
  have hn : q (verticalNeighbor (slotRep (e i.1)) (kindWall i.2)) =
      e (q (verticalNeighbor (slotRep i.1) (kindWall i.2))) := by
    let u := verticalNeighbor (0 : Square) (kindWall i.2)
    have hform (x : Square) : verticalNeighbor x (kindWall i.2) = u + x := by
      simpa only [zero_add] using chartVerticalNeighbor_add 0 x (kindWall i.2)
    have hq (s : VSlot n a b) : q (slotRep s) = s := mk_slotRep s
    rw [hform, hform, map_add, map_add, hq, hq]
    change q u + (i.1 + q (K, K)) = q u + i.1 + q (K, K)
    abel
  change (e i.1 ∈ S.image (sosMixedAxisQuotientTranslate 2 K) ∧
    (i.2 = 0 ∨ q (verticalNeighbor (slotRep (e i.1)) (kindWall i.2)) ∈
      S.image (sosMixedAxisQuotientTranslate 2 K))) ↔ ThirdValid S i
  rw [hn]
  exact and_congr (hm i.1) (or_congr Iff.rfl (hm (q (verticalNeighbor (slotRep i.1) (kindWall i.2)))))

private theorem chartThirdWall_diagonalTranslate
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (K : ℤ) (s : VSlot n a b) (w : Fin 2) :
    let ψ := sosMixedLiftTranslateReference K φ
    let t := sosMixedAxisQuotientTranslate 2 K s
    let J := verticalWallRow φ.1 (slotRep s) w
    let J' := verticalWallRow ψ.1 (slotRep t) w
    projectedPieceTiles n a b (.inr J') = projectedPieceTiles n a b (.inr J) ∧
      J'.length = J.length ∧ rowClass J' = rowClass J := by
  intro ψ t J J'
  let x := slotRep s + ((K, K) : Square)
  have hx : (QuotientAddGroup.mk x : VSlot n a b) = t := by
    let q := QuotientAddGroup.mk' (axisPeriodMap n a b 2).range
    change q (slotRep s + (K, K)) = s + q (K, K)
    rw [map_add, show q (slotRep s) = s from mk_slotRep s]
  have hψ := sosMixedLiftTranslate_monotone K φ hφ
  have hG := referenceGraph ψ hψ
  have hw : verticalWallRow ψ.1 x w = J :=
    verticalWallRow_diagonalTranslate φ.1 ((physicalFootprintReference φ hφ).ends 2)
      K (slotRep s) w
  refine ⟨?_, ?_, rfl⟩
  · change projectedPieceTiles n a b (.inr (verticalWallRow ψ.1 (slotRep t) w)) = _
    rw [← hx, projectedVerticalWall_slotRep ψ hψ hG, hw]
  · change (verticalWallRow ψ.1 (slotRep t) w).length = _
    rw [← hx, verticalWallRow_slotRep_length ψ hψ hG, hw]

/-- Each retained vertical wall on either side of the periodic atom
translation has a corresponding actual wall on the other side. -/
theorem atomVerticalRows_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    let matchWall := fun J J' : StraightRow =>
      projectedPieceTiles n a b (.inr J') = projectedPieceTiles n a b (.inr J) ∧
        J'.length = J.length ∧ rowClass J' = rowClass J
    (∀ J, .inr J ∈ atomVerticalPieces z →
      ∃ J', .inr J' ∈ atomVerticalPieces (z.diagonalTranslate K) ∧ matchWall J J') ∧
    (∀ J', .inr J' ∈ atomVerticalPieces (z.diagonalTranslate K) →
      ∃ J, .inr J ∈ atomVerticalPieces z ∧ matchWall J J') := by
  intro matchWall
  let ψ := sosMixedLiftTranslateReference K φ
  let e := sosMixedAxisQuotientTranslate_equiv (n := n) (Θ₁ := a) (Θ₂ := b) 2 K
  let F := z.history.verticalDefects
  let F' := (z.diagonalTranslate K).history.verticalDefects
  have fwd (d : ↥F) :
      sosMixedTranslateAxisDefect K d.1 ∈ F' := by
    exact Finset.mem_map.mpr ⟨d.1, d.2, rfl⟩
  have eqSlots (d : ↥F) :
      axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d.1) =
        (axisDefectStackCoverSlots d.1).image (sosMixedAxisQuotientTranslate 2 K) :=
    sosMixedTranslateAxisDefectStackCoverSlots K d.1 (z.history.verticalNonempty d.1 d.2)
  constructor
  · intro J hJ
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hJ
    obtain ⟨⟨s, k⟩, hi, he⟩ := (mem_thirdStagePieces_iff _ _ _).mp hd
    have hk : k ≠ 0 := by
      intro h
      simp [thirdPieceOf, h] at he
    have hrow : verticalWallRow φ.1 (slotRep s) (kindWall k) = J := by
      simpa [thirdPieceOf, hk] using he
    let J' := verticalWallRow ψ.1 (slotRep (e s)) (kindWall k)
    refine ⟨J', Finset.mem_biUnion.mpr
      ⟨⟨sosMixedTranslateAxisDefect K d.1, fwd d⟩, Finset.mem_attach _ _, ?_⟩, ?_⟩
    · apply (mem_thirdStagePieces_iff _ _ _).mpr
      refine ⟨(e s, k), ?_, ?_⟩
      · change ThirdValid (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d.1)) (e s, k)
        rw [eqSlots d]
        exact (chartThirdValid_diagonalTranslate _ K (s, k)).mpr hi
      · change thirdPieceOf ψ.1 (e s, k) = .inr J'
        simp [thirdPieceOf, hk, J']
    · rw [← hrow]
      exact chartThirdWall_diagonalTranslate φ hφ K s (kindWall k)
  · intro J' hJ'
    obtain ⟨d', _, hp⟩ := Finset.mem_biUnion.mp hJ'
    have hd' : d'.1 ∈ sosMixedTranslateAxisDefectFamily K F := d'.2
    obtain ⟨d, hd, hde⟩ := Finset.mem_map.mp hd'
    obtain ⟨⟨t, k⟩, hi, he⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
    have hk : k ≠ 0 := by
      intro h
      simp [thirdPieceOf, h] at he
    obtain ⟨s, rfl⟩ := e.surjective t
    have hrow : verticalWallRow ψ.1 (slotRep (e s)) (kindWall k) = J' := by
      change thirdPieceOf ψ.1 (e s, k) = .inr J' at he
      simpa [thirdPieceOf, hk] using he
    let J := verticalWallRow φ.1 (slotRep s) (kindWall k)
    refine ⟨J, Finset.mem_biUnion.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, ?_⟩, ?_⟩
    · apply (mem_thirdStagePieces_iff _ _ _).mpr
      refine ⟨(s, k), (chartThirdValid_diagonalTranslate _ K (s, k)).mp ?_,
        by simp [thirdPieceOf, hk, J]⟩
      change ThirdValid (axisDefectStackCoverSlots d'.1) (e s, k) at hi
      rw [← hde] at hi
      change ThirdValid (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d))
        (e s, k) at hi
      rw [eqSlots ⟨d, hd⟩] at hi
      exact hi
    · rw [← hrow]
      exact chartThirdWall_diagonalTranslate φ hφ K s (kindWall k)

end
end TiltedIsing.Impl.Interface
