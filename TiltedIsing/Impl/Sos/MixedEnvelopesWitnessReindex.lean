-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesEnlargedExpansion
public import TiltedIsing.Impl.Lozenge.GeometryStackReindex

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance witnessReindexTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private theorem choosePiece_eq (X Y : Finset (PeriodicTile n Θ₁ Θ₂))
    (hx : ∃ P : StackCoverPiece, X = projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = Sum.inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _))
    (hy : ∃ P : StackCoverPiece, Y = projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = Sum.inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _))
    (he : X = Y) : Classical.choose hx = Classical.choose hy := by
  cases he
  rfl

/-- The piece chosen for an actual incidence depends only on that incidence's quotient tiles,
including for an outer incidence compared to an inner one. Proof irrelevance removes the
existence proof, so changing history labels cannot change the choice (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosActualPieceRow_eq_of_occurrence_eq
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (D : (historyOverlapGraph k).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (j : SosStackCoverActualPieceIndex k D)
    (he : (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) :
    sosStackCoverComponentPeriodicPieces h C i = sosStackCoverComponentPeriodicPieces k D j := by
  exact sosStackCoverActualPieceRow_eq_of_projected_data h k C D i j he (by intros; rfl)

/-- Membership in the projected retained tube union is independent of index labels. -/
theorem mem_periodicRetainedTubeUnion_iff {ι : Type*} [Fintype ι]
    (ψ : Set (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece) (L R : ℝ)
    (q : PeriodicTile n Θ₁ Θ₂) :
    q ∈ (⋃ j : ↥(retainedRows pieces L), projectedTube n Θ₁ Θ₂ ψ (retainedRow pieces L j) R) ↔
      ∃ i J, pieces i = Sum.inr J ∧ L ≤ (J.length : ℝ) ∧
        q ∈ projectedTube n Θ₁ Θ₂ ψ J R := by
  constructor
  · intro hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    exact ⟨j.1, retainedRow pieces L j, retainedRow_piece pieces L j,
      retainedRow_length pieces L j, hj⟩
  · rintro ⟨i, J, hi, hL, hq⟩
    let j : ↥(retainedRows pieces L) :=
      ⟨i, (mem_retainedRows_iff_exists pieces L i).mpr ⟨J, hi, hL⟩⟩
    have hj : retainedRow pieces L j = J :=
      Sum.inr.inj ((retainedRow_piece pieces L j).symm.trans hi)
    exact Set.mem_iUnion.mpr ⟨j, by simpa only [hj] using hq⟩

private theorem mem_periodicRemoved_iff {α : Type*} [Fintype α]
    (f : α → StackCoverPiece) (L : ℝ) (r : PeriodicTile n Θ₁ Θ₂) :
    r ∈ (retainedRows f L).biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (f i)) ↔
    ∃ J, Sum.inr J ∈ Set.range f ∧ L ≤ (J.length : ℝ) ∧
      r ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) := by
  simp only [Finset.mem_biUnion, mem_retainedRows_iff_exists, Set.mem_range]
  constructor
  · rintro ⟨i, ⟨J, hi, hL⟩, hr⟩
    exact ⟨J, ⟨i, hi⟩, hL, hi ▸ hr⟩
  · rintro ⟨J, ⟨i, hi⟩, hL, hr⟩
    exact ⟨i, ⟨J, hi, hL⟩, hi.symm ▸ hr⟩

/-- Relabelling or repeating identical cover pieces does not change the deterministic
periodic enlargement, either its retained tubes or its uncovered remainder (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem periodicStackEnlargement_eq_of_pieceRange_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : Set (HexVertex × HexVertex)) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (hpq : Set.range p = Set.range q) (L R : ℝ) :
    periodicStackEnlargement n Θ₁ Θ₂ ψ T p L R =
      periodicStackEnlargement n Θ₁ Θ₂ ψ T q L R := by
  have hrem : periodicRowRemainder n Θ₁ Θ₂ T p L = periodicRowRemainder n Θ₁ Θ₂ T q L := by
    ext r
    simp only [periodicRowRemainder, Finset.mem_sdiff, mem_periodicRemoved_iff, hpq]
  unfold periodicStackEnlargement
  rw [hrem]
  congr 1
  ext r
  rw [mem_periodicRetainedTubeUnion_iff, mem_periodicRetainedTubeUnion_iff]
  constructor
  · rintro ⟨i, J, hi, hL, hr⟩
    obtain ⟨j, hj⟩ := (show Sum.inr J ∈ Set.range q from hpq ▸ ⟨i, hi⟩)
    exact ⟨j, J, hj, hL, hr⟩
  · rintro ⟨j, J, hj, hL, hr⟩
    obtain ⟨i, hi⟩ := (show Sum.inr J ∈ Set.range p from hpq.symm ▸ ⟨j, hj⟩)
    exact ⟨i, J, hi, hL, hr⟩

/-- Equality of the sets of incidence slices suffices for equality of all chosen piece
ranges. Repeated incidences are immaterial to the witness construction. -/
theorem sosPieceRange_eq_of_occurrenceRange_eq
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (D : (historyOverlapGraph k).ConnectedComponent)
    (he : Set.range (fun i : SosStackCoverActualPieceIndex h C =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) =
      Set.range (fun j : SosStackCoverActualPieceIndex k D =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)))) :
    Set.range (sosStackCoverComponentPeriodicPieces h C) =
      Set.range (sosStackCoverComponentPeriodicPieces k D) := by
  ext P
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := he ▸ (Set.mem_range_self i)
    exact ⟨j, (sosActualPieceRow_eq_of_occurrence_eq h k C D i j hj.symm).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := he.symm ▸ (Set.mem_range_self j)
    exact ⟨i, sosActualPieceRow_eq_of_occurrence_eq h k C D i j hi⟩

/-- The selected pattern is intrinsic in the base footprint, allocated excess and occurrence
cover. In the low branch the deterministic construction field identifies the chosen witness,
so no arbitrary witness is transported (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedComponentPattern_eq_of_data_eq {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (D : (historyOverlapGraph k).ConnectedComponent)
    (hT : sosStackCoverComponentPeriodicTiles h C = sosStackCoverComponentPeriodicTiles k D)
    (hE : sosComponentTotalExcess h C = sosComponentTotalExcess k D)
    (hp : Set.range (sosStackCoverComponentPeriodicPieces h C) =
      Set.range (sosStackCoverComponentPeriodicPieces k D)) :
    sosEnlargedComponentPattern S h C = sosEnlargedComponentPattern S k D := by
  by_cases hh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C
  · have hk : ((sosStackCoverComponentPeriodicTiles k D).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess k D := by rwa [← hT, ← hE]
    have hleft : sosEnlargedComponentPattern S h C = sosStackCoverComponentPeriodicTiles h C := by
      unfold sosEnlargedComponentPattern
      split_ifs
      rfl
    have hright : sosEnlargedComponentPattern S k D = sosStackCoverComponentPeriodicTiles k D := by
      unfold sosEnlargedComponentPattern
      split_ifs
      rfl
    exact hleft.trans (hT.trans hright.symm)
  · have hk : sosComponentTotalExcess k D <
        ((sosStackCoverComponentPeriodicTiles k D).card : ℝ) / Real.sqrt β := by
      rw [← hT, ← hE]
      exact lt_of_not_ge hh
    apply Finset.coe_injective
    rw [(sosEnlargedComponentPattern_isWitness_of_lowExcess S h C (lt_of_not_ge hh)).construction,
      (sosEnlargedComponentPattern_isWitness_of_lowExcess S k D hk).construction, hT]
    exact periodicStackEnlargement_eq_of_pieceRange_eq _ _ _ _ hp _ _

end
end TiltedIsing.Impl.Sos
end
