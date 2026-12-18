-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateFamilyRows

/-! # Retained-row correspondence at cutoff one -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance retainedAtOneTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Retained family rows correspond by projected tiles and class at every cutoff at least one. -/
theorem interfaceFamilyRetained_class_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L : ℝ) (hL : 1 ≤ L) :
    let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
    let p := fun i : ↥(familyPieces B) => i.1
    let q := fun i : ↥(familyPieces B') => i.1
    (∀ i : ↥(retainedRows p L), ∃ j : ↥(retainedRows q L),
      projectedPieceTiles n a b (q j) = (projectedPieceTiles n a b (p i)).image
        (periodicTileShift n a b (diagProj u)) ∧
      rowClass (retainedRow q L j) = rowClass (retainedRow p L i)) ∧
    (∀ j : ↥(retainedRows q L), ∃ i : ↥(retainedRows p L),
      projectedPieceTiles n a b (q j) = (projectedPieceTiles n a b (p i)).image
        (periodicTileShift n a b (diagProj u)) ∧
      rowClass (retainedRow q L j) = rowClass (retainedRow p L i)) := by
  dsimp only
  let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
  let p := fun i : ↥(familyPieces B) => i.1
  let q := fun i : ↥(familyPieces B') => i.1
  constructor
  · intro i
    let J := retainedRow p L i
    have hpiece : p i.1 = .inr J := retainedRow_piece p L i
    have hinj : Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _) :=
      (familyPieces_rows B i.1.2 hpiece).2
    have hlen : 1 ≤ J.length := by
      have hr : (1 : ℝ) ≤ (J.length : ℝ) := hL.trans (retainedRow_length p L i)
      exact_mod_cast hr
    have hpos : 1 ≤ (projectedPieceTiles n a b (.inr J)).card := by
      rw [sosSmallLocality_projectedRow_card J hinj]
      exact hlen
    have hp : .inr J ∈ familyPieces B := hpiece ▸ i.1.2
    obtain ⟨K, hK, he, hc⟩ := interfaceFamilyRow_forward (hφ' := hφ') u h B J hp hpos
    let j : ↥(familyPieces B') := ⟨.inr K, hK⟩
    have hinjK : Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _) :=
      (familyPieces_rows B' hK rfl).2
    have hcard := congrArg Finset.card he
    rw [Finset.card_image_of_injective _ (periodicTileShift n a b (diagProj u)).injective,
      sosSmallLocality_projectedRow_card J hinj, sosSmallLocality_projectedRow_card K hinjK] at hcard
    have hj : j ∈ retainedRows q L := (mem_retainedRows_iff_exists q L j).mpr
      ⟨K, rfl, by rw [hcard]; exact retainedRow_length p L i⟩
    have hKrow : retainedRow q L ⟨j, hj⟩ = K := Sum.inr.inj ((retainedRow_piece q L ⟨j, hj⟩).symm.trans rfl)
    refine ⟨⟨j, hj⟩, ?_, ?_⟩
    · simpa [p, q, j, hpiece] using he
    · change rowClass (retainedRow q L ⟨j, hj⟩) = rowClass J
      rw [hKrow]
      exact hc
  · intro j
    let K := retainedRow q L j
    have hpiece : q j.1 = .inr K := retainedRow_piece q L j
    have hinj : Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _) :=
      (familyPieces_rows B' j.1.2 hpiece).2
    have hlen : 1 ≤ K.length := by
      have hr : (1 : ℝ) ≤ (K.length : ℝ) := hL.trans (retainedRow_length q L j)
      exact_mod_cast hr
    have hpos : 1 ≤ (projectedPieceTiles n a b (.inr K)).card := by
      rw [sosSmallLocality_projectedRow_card K hinj]
      exact hlen
    have hqmem : .inr K ∈ familyPieces B' := hpiece ▸ j.1.2
    obtain ⟨J, hJ, he, hc⟩ := interfaceFamilyRow_backward u h B K hqmem hpos
    let i : ↥(familyPieces B) := ⟨.inr J, hJ⟩
    have hinjJ : Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _) :=
      (familyPieces_rows B hJ rfl).2
    have hcard := congrArg Finset.card he
    rw [Finset.card_image_of_injective _ (periodicTileShift n a b (diagProj u)).injective,
      sosSmallLocality_projectedRow_card J hinjJ, sosSmallLocality_projectedRow_card K hinj] at hcard
    have hi : i ∈ retainedRows p L := (mem_retainedRows_iff_exists p L i).mpr
      ⟨J, rfl, by rw [← hcard]; exact retainedRow_length q L j⟩
    have hJrow : retainedRow p L ⟨i, hi⟩ = J := Sum.inr.inj ((retainedRow_piece p L ⟨i, hi⟩).symm.trans rfl)
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · simpa [p, q, i, hpiece] using he
    · change rowClass K = rowClass (retainedRow p L ⟨i, hi⟩)
      rw [hJrow]
      exact hc

end
end TiltedIsing.Impl.Transfer
