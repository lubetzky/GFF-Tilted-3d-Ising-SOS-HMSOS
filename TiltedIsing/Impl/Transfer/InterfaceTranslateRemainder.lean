-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateRowsRelations

/-! # Translation of the discarded row remainder -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
variable {n a b : ℕ+}

/-- Corresponding projected pieces carry the row remainder by the same tile equivalence. -/
theorem interfaceTranslateRowRemainder_of_pieceRelations
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : PeriodicTile n a b ≃ PeriodicTile n a b)
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (f : ι → κ) (g : κ → ι) (L : ℝ) (hP : P' = P.image t)
    (hp : ∀ i j, (j = f i ∨ i = g j) → projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image t)
    (hret : ∀ i j, (j = f i ∨ i = g j) →
      (i ∈ retainedRows p L ↔ j ∈ retainedRows q L)) :
    periodicRowRemainder n a b P' q L = (periodicRowRemainder n a b P p L).image t := by
  have hremoved (s : PeriodicTile n a b) :
      t s ∈ (retainedRows q L).biUnion (fun j => projectedPieceTiles n a b (q j)) ↔
        s ∈ (retainedRows p L).biUnion (fun i => projectedPieceTiles n a b (p i)) := by
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hs⟩
      let i := g j
      have hr : j = f i ∨ i = g j := Or.inr rfl
      rw [hp i j hr] at hs
      obtain ⟨r, hmem, he⟩ := Finset.mem_image.mp hs
      exact ⟨i, (hret i j hr).mpr hj, (t.injective he) ▸ hmem⟩
    · rintro ⟨i, hi, hs⟩
      refine ⟨f i, (hret i (f i) (Or.inl rfl)).mp hi, ?_⟩
      rw [hp i (f i) (Or.inl rfl)]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  ext z
  obtain ⟨s, rfl⟩ := t.surjective z
  have hmem (S : Finset (PeriodicTile n a b)) : t s ∈ S.image t ↔ s ∈ S := by
    constructor
    · intro hs
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hs
      exact (t.injective he) ▸ hr
    · intro hs
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  rw [hmem]
  simp only [periodicRowRemainder, Finset.mem_sdiff, hP, hmem]
  apply and_congr_right
  intro _
  simpa only [Finset.mem_biUnion] using not_congr (hremoved s)

/-- Non-unique projected counterparts suffice to transport the remainder. -/
theorem interfaceTranslateRowRemainder_of_projectedExistence
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : PeriodicTile n a b ≃ PeriodicTile n a b)
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (L : ℝ) (hL : 1 < L) (hP : P' = P.image t)
    (hp : ∀ i J, p i = .inr J → Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hq : ∀ j J, q j = .inr J → Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hf : ∀ i, ∃ j, projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image t)
    (hg : ∀ j, ∃ i, projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image t) :
    periodicRowRemainder n a b P' q L = (periodicRowRemainder n a b P p L).image t := by
  let f : ι → κ := fun i => Classical.choose (hf i)
  let g : κ → ι := fun j => Classical.choose (hg j)
  have he : ∀ i j, (j = f i ∨ i = g j) → projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image t := by
    intro i j h
    rcases h with h | h
    · subst j
      exact Classical.choose_spec (hf i)
    · subst i
      exact Classical.choose_spec (hg j)
  apply interfaceTranslateRowRemainder_of_pieceRelations t P P' p q f g L hP he
  intro i j hij
  rw [sosSmallLocality_retained_iff_projectedCard p L hL hp,
    sosSmallLocality_retained_iff_projectedCard q L hL hq,
    he i j hij, Finset.card_image_of_injective _ t.injective]

end
end TiltedIsing.Impl.Transfer
