-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowerSingleton
public import TiltedIsing.Impl.Transfer.InterfaceTranslateThirdRows

/-! # Class-preserving family-row correspondence including one-tile rows -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance familyRowsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A piece with at least two projected tiles is necessarily a row. -/
theorem stackPiece_row_of_projected_card_ge_two {n a b : ℕ+} (p : StackCoverPiece)
    (hc : 2 ≤ (projectedPieceTiles n a b p).card) : ∃ J, p = .inr J := by
  cases p with
  | inl e => simp [projectedPieceTiles] at hc
  | inr J => exact ⟨J, rfl⟩

/-- Each vertical atom row has a class-preserving translated row. -/
theorem interfaceAtomVerticalRow_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ) (J : StraightRow)
    (hp : .inr J ∈ atomVerticalPieces G) :
    ∃ K, .inr K ∈ atomVerticalPieces (interfaceAtomTr (hφ0' := hφ') u h G) ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  obtain ⟨d, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨K, hK, he, hc⟩ := interfaceThirdDefect_row_forward hφ
    ((physicalFootprintReference φ hφ).ends 2) u h rfl d.1
    (G.history.verticalNonempty d.1 d.2) J hp
  refine ⟨K, ?_, he, hc⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨interfaceTranslateAxisDefect u rfl d.1, ?_⟩, Finset.mem_attach _ _, hK⟩
  change interfaceTranslateAxisDefect u rfl d.1 ∈ interfaceTranslateDefectFamily u rfl G.history.verticalDefects
  exact Finset.mem_image.mpr ⟨d.1, d.2, rfl⟩

/-- Every translated vertical atom row has a class-preserving original row. -/
theorem interfaceAtomVerticalRow_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ) (K : StraightRow)
    (hq : .inr K ∈ atomVerticalPieces (interfaceAtomTr (hφ0' := hφ') u h G)) :
    ∃ J, .inr J ∈ atomVerticalPieces G ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  obtain ⟨d', _, hq⟩ := Finset.mem_biUnion.mp hq
  have hd' : d'.1 ∈ interfaceTranslateDefectFamily u rfl G.history.verticalDefects := d'.2
  obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hd'
  rw [← heq] at hq
  obtain ⟨J, hJ, he, hc⟩ := interfaceThirdDefect_row_backward hφ
    ((physicalFootprintReference φ hφ).ends 2) u h rfl d
    (G.history.verticalNonempty d hd) K hq
  exact ⟨J, Finset.mem_biUnion.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, hJ⟩, he, hc⟩

/-- Every nonempty projected family row has a class-preserving translated row. -/
theorem interfaceFamilyRow_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (J : StraightRow)
    (hp : .inr J ∈ familyPieces B) (hpos : 1 ≤ (projectedPieceTiles n a b (.inr J)).card) :
    ∃ K, .inr K ∈ familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩) ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨G, hG, hp⟩ := Finset.mem_biUnion.mp hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have hc := interfaceAtomLowerPiece_row_card_ge_two G hp hpos rfl
      obtain ⟨q, hq, he, hclass⟩ := interfaceAtomLowerPieces_class_forward (hφ' := hφ') u h G hp hc
      have hqc : 2 ≤ (projectedPieceTiles n a b q).card := by
        rw [he, Finset.card_image_of_injective _ (periodicTileShift n a b (diagProj u)).injective]
        exact hc
      obtain ⟨K, rfl⟩ := stackPiece_row_of_projected_card_ge_two q hqc
      exact ⟨K, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_, Finset.mem_map.mpr ⟨G, hG, rfl⟩, Finset.mem_union_left _ hq⟩), he, hclass J K rfl rfl⟩
    · obtain ⟨K, hK, he, hc⟩ := interfaceAtomVerticalRow_forward (hφ' := hφ') u h G J hp
      exact ⟨K, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_, Finset.mem_map.mpr ⟨G, hG, rfl⟩, Finset.mem_union_right _ hK⟩), he, hc⟩
  · obtain ⟨s, _, he⟩ := Finset.mem_image.mp hp
    cases he

/-- Every nonempty translated family row has a class-preserving original row. -/
theorem interfaceFamilyRow_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : StraightRow)
    (hq : .inr K ∈ familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩)) (hpos : 1 ≤ (projectedPieceTiles n a b (.inr K)).card) :
    ∃ J, .inr J ∈ familyPieces B ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨G', hG', hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨G, hG, rfl⟩ := Finset.mem_map.mp hG'
    rcases Finset.mem_union.mp hq with hq | hq
    · have hc := interfaceAtomLowerPiece_row_card_ge_two (interfaceAtomTr (hφ0' := hφ') u h G) hq hpos rfl
      obtain ⟨p, hp, he, hclass⟩ := interfaceAtomLowerPieces_class_backward u h G hq hc
      have hpc : 2 ≤ (projectedPieceTiles n a b p).card := by
        rw [he, Finset.card_image_of_injective _ (periodicTileShift n a b (diagProj u)).injective] at hc
        exact hc
      obtain ⟨J, rfl⟩ := stackPiece_row_of_projected_card_ge_two p hpc
      exact ⟨J, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨G, hG, Finset.mem_union_left _ hp⟩), he, hclass J K rfl rfl⟩
    · obtain ⟨J, hJ, he, hc⟩ := interfaceAtomVerticalRow_backward u h G K hq
      exact ⟨J, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨G, hG, Finset.mem_union_right _ hJ⟩), he, hc⟩
  · obtain ⟨s, _, he⟩ := Finset.mem_image.mp hq
    cases he

end
end TiltedIsing.Impl.Transfer
