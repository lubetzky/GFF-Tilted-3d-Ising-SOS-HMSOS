-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest

/-!
# Intrinsic reindexing and closure of the complete-wall witness

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: the long-row split depends on its cover pieces, and
not on their enumeration; the ambient tiling is needed only to close
the ball cores inside the common pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A retained index is precisely a row with the required length. -/
theorem mem_retainedRows_iff_exists {ι : Type*} [Fintype ι]
    (pieces : ι → StackCoverPiece) (L : ℝ) (i : ι) :
    i ∈ retainedRows pieces L ↔ ∃ J, pieces i = Sum.inr J ∧ L ≤ (J.length : ℝ) := by
  cases hp : pieces i <;> simp [retainedRows, hp]

/-- Enumeration-free membership in the retained tube union. -/
theorem mem_retainedTubeUnion_iff {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece) (L R : ℝ)
    (e : HexVertex × HexVertex) :
    e ∈ (⋃ j : ↥(retainedRows pieces L), straightTube φ (retainedRow pieces L j) R) ↔
      ∃ i J, pieces i = Sum.inr J ∧ L ≤ (J.length : ℝ) ∧ e ∈ straightTube φ J R := by
  constructor
  · intro he
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    exact ⟨j.val, retainedRow pieces L j, retainedRow_piece pieces L j,
      retainedRow_length pieces L j, hj⟩
  · rintro ⟨i, J, hi, hL, he⟩
    let j : ↥(retainedRows pieces L) :=
      ⟨i, (mem_retainedRows_iff_exists pieces L i).mpr ⟨J, hi, hL⟩⟩
    have hr : retainedRow pieces L j = J := Sum.inr.inj ((retainedRow_piece pieces L j).symm.trans hi)
    exact mem_iUnion.mpr ⟨j, by simpa only [hr] using he⟩

/-- Only the range of cover pieces matters for the removed tiles. -/
theorem rowRemainder_eq_of_range_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : Finset (HexVertex × HexVertex)) (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (hpq : Set.range p = Set.range q) (L : ℝ) : rowRemainder T p L = rowRemainder T q L := by
  have hret (e : HexVertex × HexVertex) :
      e ∈ (retainedRows p L).biUnion (fun i => pieceTiles (p i)) ↔
      ∃ J, Sum.inr J ∈ Set.range p ∧ L ≤ (J.length : ℝ) ∧ e ∈ J.tiles := by
    simp only [Finset.mem_biUnion, mem_retainedRows_iff_exists, Set.mem_range]
    constructor
    · rintro ⟨i, ⟨J, hi, hL⟩, he⟩
      exact ⟨J, ⟨i, hi⟩, hL, by simpa [hi, pieceTiles] using he⟩
    · rintro ⟨J, ⟨i, hi⟩, hL, he⟩
      exact ⟨i, ⟨J, hi, hL⟩, by simpa [hi, pieceTiles] using he⟩
  have hretq (e : HexVertex × HexVertex) :
      e ∈ (retainedRows q L).biUnion (fun i => pieceTiles (q i)) ↔
      ∃ J, Sum.inr J ∈ Set.range q ∧ L ≤ (J.length : ℝ) ∧ e ∈ J.tiles := by
    simp only [Finset.mem_biUnion, mem_retainedRows_iff_exists, Set.mem_range]
    constructor
    · rintro ⟨i, ⟨J, hi, hL⟩, he⟩
      exact ⟨J, ⟨i, hi⟩, hL, by simpa [hi, pieceTiles] using he⟩
    · rintro ⟨J, ⟨i, hi⟩, hL, he⟩
      exact ⟨i, ⟨J, hi, hL⟩, by simpa [hi, pieceTiles] using he⟩
  ext e
  simp only [rowRemainder, Finset.mem_sdiff, hret, hretq, hpq]

/-- The deterministic witness depends on the range of its cover
pieces, rather than on their labels. -/
theorem stackEnlargement_eq_of_range_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : Set (HexVertex × HexVertex)) (T : Finset (HexVertex × HexVertex))
    (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (hpq : Set.range p = Set.range q) (L R : ℝ) :
    stackEnlargement φ T p L R = stackEnlargement φ T q L R := by
  rw [stackEnlargement, stackEnlargement, rowRemainder_eq_of_range_eq T p q hpq L]
  congr 1
  ext e
  rw [mem_retainedTubeUnion_iff, mem_retainedTubeUnion_iff]
  constructor
  · rintro ⟨i, J, hi, hL, he⟩
    have hm : Sum.inr J ∈ Set.range q := hpq ▸ ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, J, hj, hL, he⟩
  · rintro ⟨j, J, hj, hL, he⟩
    have hm : Sum.inr J ∈ Set.range p := hpq.symm ▸ ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, J, hi, hL, he⟩


/-- Every row core is an open union of Euclidean balls, including an
empty row (Lemma 3.3 [`lem:straight-tube`]; Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem rowBallUnion_isOpen (J : StraightRow) (R : ℝ) : IsOpen (rowBallUnion J R) := by
  have he : rowBallUnion J R = ⋃ c ∈ lozengeCenter '' (J.tiles : Set _), triangularBall c R := by
    ext x
    simp [rowBallUnion, triangularBallUnion]
  rw [he]
  apply isOpen_iUnion
  intro c
  apply isOpen_iUnion
  intro hc
  rw [← diagonalEuclidean_preimage_ball]
  exact Metric.isOpen_ball.preimage diagonalEuclideanEquiv.continuous

/-- If the deterministic witness closes inside a common pattern,
the surrounding reference tiling does not affect it (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem stackEnlargement_ambient_eq_of_subset {ι : Type*} [Fintype ι]
    (φ ψ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hψ : IsPerfectHoneycombMatching ψ)
    (P T : Finset (HexVertex × HexVertex))
    (hPφ : (P : Set _) ⊆ φ) (hPψ : (P : Set _) ⊆ ψ)
    (p : ι → StackCoverPiece) (L R : ℝ)
    (hcl : stackEnlargement φ T p L R ⊆ (P : Set _)) :
    stackEnlargement ψ T p L R = stackEnlargement φ T p L R := by
  have htube (j : ↥(retainedRows p L)) :
      straightTube ψ (retainedRow p L j) R = straightTube φ (retainedRow p L j) R := by
    apply tilingClosure_eq_of_subset_commonPattern φ ψ hφ hψ P hPφ hPψ
      (rowBallUnion (retainedRow p L j) R) (rowBallUnion_isOpen _ _)
    intro e he
    exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨j, he⟩))
  unfold stackEnlargement
  simp only [htube]

end
end TiltedIsing.Impl.Lozenge
