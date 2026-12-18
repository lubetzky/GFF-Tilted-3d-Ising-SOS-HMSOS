-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateStack

/-! # Transport of stacks with nonunique piece representatives -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
variable {n a b : ℕ+}

/-- Transport the periodic stack construction when tiles, pieces and tubes correspond. -/
theorem interfaceTranslateStackEnlargement_of_pieceRelations
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : PeriodicTile n a b ≃ PeriodicTile n a b) (χ ψ : Set (HexVertex × HexVertex))
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (f : ι → κ) (g : κ → ι) (L R : ℝ) (hP : P' = P.image t)
    (hp : ∀ i j, (j = f i ∨ i = g j) → projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image t)
    (hret : ∀ i j, (j = f i ∨ i = g j) →
      (i ∈ retainedRows p L ↔ j ∈ retainedRows q L))
    (hrow : ∀ i j, (j = f i ∨ i = g j) → ∀ J K, p i = .inr J → q j = .inr K →
      ∀ s, t s ∈ projectedTube n a b ψ K R ↔ s ∈ projectedTube n a b χ J R) :
    periodicStackEnlargement n a b ψ P' q L R =
      t '' periodicStackEnlargement n a b χ P p L R := by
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
  have hmem (S : Finset (PeriodicTile n a b)) (s : PeriodicTile n a b) :
      t s ∈ S.image t ↔ s ∈ S := by
    constructor
    · intro hs
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hs
      exact (t.injective he) ▸ hr
    · intro hs
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  ext z
  obtain ⟨s, rfl⟩ := t.surjective z
  have himage (F : Set (PeriodicTile n a b)) : t s ∈ t '' F ↔ s ∈ F :=
    t.injective.mem_set_image
  rw [himage]
  change t s ∈ periodicStackEnlargement n a b (ψ) P' q L R ↔
    s ∈ periodicStackEnlargement n a b (χ) P p L R
  unfold periodicStackEnlargement
  simp only [Set.mem_union, Finset.mem_coe, periodicRowRemainder, Finset.mem_sdiff]
  apply or_congr ?_ ?_
  · rw [mem_periodicRetainedTubeUnion_iff, mem_periodicRetainedTubeUnion_iff]
    constructor
    · rintro ⟨j, K, hk, hK, hs⟩
      let i := g j
      have hr : j = f i ∨ i = g j := Or.inr rfl
      have hqret := (mem_retainedRows_iff_exists q L j).mpr ⟨K, hk, hK⟩
      obtain ⟨J, hi, hJ⟩ := (mem_retainedRows_iff_exists p L i).mp ((hret i j hr).mpr hqret)
      exact ⟨i, J, hi, hJ, (hrow i j hr J K hi hk s).mp hs⟩
    · rintro ⟨i, J, hi, hJ, hs⟩
      have hpret := (mem_retainedRows_iff_exists p L i).mpr ⟨J, hi, hJ⟩
      obtain ⟨K, hk, hK⟩ := (mem_retainedRows_iff_exists q L (f i)).mp ((hret i (f i) (Or.inl rfl)).mp hpret)
      exact ⟨f i, K, hk, hK, (hrow i (f i) (Or.inl rfl) J K hi hk s).mpr hs⟩
  · rw [hP, hmem]
    apply and_congr_right
    intro _
    simpa only [Finset.mem_biUnion] using not_congr (hremoved s)

end
end TiltedIsing.Impl.Transfer
