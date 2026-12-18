-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyRowRemainder

/-! # Origins of rows in the family cover

The rows used in the stack construction come from lower components or from
vertical walls of third-stage slots (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; §4 [`sec:model-grassmann`]).  Added pieces are singletons and cannot contribute a row.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Every actual family row is a lower-cover row or a complete vertical wall
at a valid third-stage slot, including walls of length one. -/
theorem familyPieces_row_origins
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (J : StraightRow) :
    Sum.inr J ∈ familyPieces B ↔
      ∃ a ∈ B, (∃ C, Sum.inr J ∈ lowerPieces a.history.lower C) ∨
        ∃ d ∈ a.history.verticalDefects, ∃ i,
          ThirdValid (axisDefectStackCoverSlots d) i ∧ i.2 ≠ 0 ∧
            verticalWallRow φ.1 (slotRep i.1) (kindWall i.2) = J := by
  rw [familyPieces_row_mem_iff]
  constructor
  · rintro ⟨a, ha, hp⟩
    refine ⟨a, ha, ?_⟩
    rcases (mem_atomPieces_iff a _).mp hp with h | ⟨d, hd, hp⟩
    · exact Or.inl h
    · obtain ⟨i, hi, he⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
      have hk : i.2 ≠ 0 := by
        intro hzero
        simp [thirdPieceOf, hzero] at he
      exact Or.inr ⟨d, hd, i, hi, hk, by simpa [thirdPieceOf, hk] using he⟩
  · rintro ⟨a, ha, h | ⟨d, hd, i, hi, hk, he⟩⟩
    · exact ⟨a, ha, (mem_atomPieces_iff a _).mpr (Or.inl h)⟩
    · refine ⟨a, ha, (mem_atomPieces_iff a _).mpr (Or.inr ⟨d, hd, ?_⟩)⟩
      exact (mem_thirdStagePieces_iff _ _ _).mpr ⟨i, hi, by simp [thirdPieceOf, hk, he]⟩

/-- Retained family rows have exactly the same two origins, with the stack
cutoff imposed on their length. -/
theorem familyPieces_retainedRow_origins
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (L : ℝ)
    (J : StraightRow) :
    (∃ i : ↥(retainedRows (fun p : ↥(familyPieces B) => p.1) L),
      retainedRow (fun p : ↥(familyPieces B) => p.1) L i = J) ↔
    (∃ a ∈ B, (∃ C, Sum.inr J ∈ lowerPieces a.history.lower C) ∨
        ∃ d ∈ a.history.verticalDefects, ∃ i,
          ThirdValid (axisDefectStackCoverSlots d) i ∧ i.2 ≠ 0 ∧
            verticalWallRow φ.1 (slotRep i.1) (kindWall i.2) = J) ∧
      L ≤ (J.length : ℝ) := by
  rw [familyPieces_retainedRow_iff, ← familyPieces_row_mem_iff, familyPieces_row_origins]

end
end TiltedIsing.Impl.Interface
