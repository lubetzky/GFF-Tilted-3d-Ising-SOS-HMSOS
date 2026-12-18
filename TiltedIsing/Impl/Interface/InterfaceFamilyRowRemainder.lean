-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyTileUnion
public import TiltedIsing.Impl.Interface.InterfaceWitnessRowIndependence

/-! # Long rows in the expanded family cover

The remainder in the stack construction (the proof of Proposition 3.10 [`prop:periodic-witness`]) can be read
directly from the atom rows of the expanded family (§4 [`sec:model-grassmann`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- For the actual family cover, retention is determined by the cardinality
of the projected piece when the threshold exceeds one. -/
theorem familyPiece_retained_iff_projectedCard
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))
    (L : ℝ) (hL : 1 < L) (p : ↥(familyPieces B)) :
    p ∈ retainedRows (fun q : ↥(familyPieces B) => q.1) L ↔
      L ≤ ((projectedPieceTiles n Θ₁ Θ₂ p.1).card : ℝ) := by
  apply interface_retained_iff_projectedCard _ L hL
  intro i J hi
  exact (familyPieces_rows B i.2 hi).2

/-- A tile remains precisely when it belongs to the expanded family and
no sufficiently long atom row covers it. -/
theorem familyRowRemainder_mem_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))
    (L : ℝ) (t : PeriodicTile n Θ₁ Θ₂) :
    t ∈ periodicRowRemainder n Θ₁ Θ₂ (familyTiles B)
      (fun q : ↥(familyPieces B) => q.1) L ↔
    t ∈ familyTiles B ∧ ¬ ∃ a ∈ B, ∃ J : StraightRow,
      Sum.inr J ∈ atomPieces a ∧ L ≤ (J.length : ℝ) ∧
        t ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) := by
  classical
  simp only [periodicRowRemainder, Finset.mem_sdiff, Finset.mem_biUnion]
  have hex : (∃ p ∈ retainedRows (fun q : ↥(familyPieces B) => q.1) L,
      t ∈ projectedPieceTiles n Θ₁ Θ₂ p.1) ↔
      ∃ a ∈ B, ∃ J : StraightRow, Sum.inr J ∈ atomPieces a ∧
        L ≤ (J.length : ℝ) ∧ t ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) := by
    constructor
    · rintro ⟨p, hp, ht⟩
      let i : ↥(retainedRows (fun q : ↥(familyPieces B) => q.1) L) := ⟨p, hp⟩
      let J := retainedRow (fun q : ↥(familyPieces B) => q.1) L i
      obtain ⟨⟨a, ha, hJ⟩, hlen⟩ := (familyPieces_retainedRow_iff B L J).mp ⟨i, rfl⟩
      refine ⟨a, ha, J, hJ, hlen, ?_⟩
      rw [← retainedRow_piece (fun q : ↥(familyPieces B) => q.1) L i]
      exact ht
    · rintro ⟨a, ha, J, hJ, hlen, ht⟩
      obtain ⟨i, hi⟩ := (familyPieces_retainedRow_iff B L J).mpr ⟨⟨a, ha, hJ⟩, hlen⟩
      refine ⟨i.1, i.2, ?_⟩
      have hp := retainedRow_piece (fun q : ↥(familyPieces B) => q.1) L i
      rw [hi] at hp
      rw [hp]
      exact ht
  exact and_congr_right fun _ => not_congr hex

end
end TiltedIsing.Impl.Interface
