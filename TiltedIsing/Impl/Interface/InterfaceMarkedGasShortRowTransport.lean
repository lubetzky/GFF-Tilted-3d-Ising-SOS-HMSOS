-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprint
public import TiltedIsing.Impl.Lozenge.GeometryEnlargedPatternLocality
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness

/-! # Transport of periodic enlargements through short cover pieces -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem periodicEnlargement_mem_rows {α : Type*} [Fintype α]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (L R : ℝ) (f : α → StackCoverPiece)
    (x : PeriodicTile n Θ₁ Θ₂) :
      x ∈ periodicStackEnlargement n Θ₁ Θ₂ φ T f L R ↔
    (∃ J, Sum.inr J ∈ Set.range f ∧ L ≤ (J.length : ℝ) ∧
      x ∈ projectedTube n Θ₁ Θ₂ φ J R) ∨
    (x ∈ T ∧ ¬ ∃ J, Sum.inr J ∈ Set.range f ∧ L ≤ (J.length : ℝ) ∧
      x ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)) := by
  have he {Q : StraightRow → Prop} :
      (∃ j : ↥(retainedRows f L), Q (retainedRow f L j)) ↔
        ∃ J, Sum.inr J ∈ Set.range f ∧ L ≤ (J.length : ℝ) ∧ Q J := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, ⟨j.val, retainedRow_piece f L j⟩, retainedRow_length f L j, hj⟩
    · rintro ⟨J, ⟨i, hi⟩, hL, hJ⟩
      let j : ↥(retainedRows f L) := ⟨i, (mem_retainedRows_iff_exists f L i).2 ⟨J, hi, hL⟩⟩
      have hj : retainedRow f L j = J := Sum.inr.inj ((retainedRow_piece f L j).symm.trans hi)
      exact ⟨j, by simpa only [hj] using hJ⟩
  have hremoved :
      (∃ i ∈ retainedRows f L, x ∈ projectedPieceTiles n Θ₁ Θ₂ (f i)) ↔
        ∃ j : ↥(retainedRows f L),
          x ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr (retainedRow f L j)) := by
    constructor
    · rintro ⟨i, hi, hx⟩
      let j : ↥(retainedRows f L) := ⟨i, hi⟩
      exact ⟨j, by simpa only [← retainedRow_piece f L j] using hx⟩
    · rintro ⟨j, hx⟩
      exact ⟨j.val, j.property, by simpa only [← retainedRow_piece f L j] using hx⟩
  simp only [periodicStackEnlargement, Set.mem_union, Set.mem_iUnion, periodicRowRemainder,
    Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, hremoved]
  rw [he (Q := fun J => x ∈ projectedTube n Θ₁ Θ₂ φ J R),
    he (Q := fun J => x ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J))]

/-- The periodic enlargement depends on a cover only through its retained rows.
In particular, changes between dots and rows shorter than the retention threshold
have no effect. -/
theorem interfacePeriodicEnlargement_eq_of_retainedRows
    {ι κ : Type*} [Fintype ι] [Fintype κ] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (p : ι → StackCoverPiece) (q : κ → StackCoverPiece) (L R : ℝ)
    (hrows : ∀ J, L ≤ (J.length : ℝ) →
      (Sum.inr J ∈ Set.range p ↔ Sum.inr J ∈ Set.range q)) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T p L R =
      periodicStackEnlargement n Θ₁ Θ₂ φ T q L R := by
  ext x
  rw [periodicEnlargement_mem_rows n Θ₁ Θ₂ φ T L R p x,
    periodicEnlargement_mem_rows n Θ₁ Θ₂ φ T L R q x]
  have h {Q : StraightRow → Prop} :
      (∃ J, Sum.inr J ∈ Set.range p ∧ L ≤ (J.length : ℝ) ∧ Q J) ↔
        ∃ J, Sum.inr J ∈ Set.range q ∧ L ≤ (J.length : ℝ) ∧ Q J := by
    constructor <;> rintro ⟨J, hp, hL, hQ⟩
    · exact ⟨J, (hrows J hL).mp hp, hL, hQ⟩
    · exact ⟨J, (hrows J hL).mpr hp, hL, hQ⟩
  rw [h (Q := fun J => x ∈ projectedTube n Θ₁ Θ₂ φ J R),
    h (Q := fun J => x ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J))]

/-- A retained row may be replaced by any row with the same projected tiles and
projected tube. This criterion does not require the chosen lifts themselves to agree. -/
theorem interfacePeriodicEnlargement_eq_of_rowObservables
    {ι κ : Type*} [Fintype ι] [Fintype κ] (n Θ₁ Θ₂ : ℕ+)
    (φ ψ : Set (HexVertex × HexVertex)) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (p : ι → StackCoverPiece) (q : κ → StackCoverPiece) (L R : ℝ)
    (hforward : ∀ J, Sum.inr J ∈ Set.range p → L ≤ (J.length : ℝ) →
      ∃ K, Sum.inr K ∈ Set.range q ∧ L ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) =
          projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ∧
        projectedTube n Θ₁ Θ₂ φ J R = projectedTube n Θ₁ Θ₂ ψ K R)
    (hbackward : ∀ K, Sum.inr K ∈ Set.range q → L ≤ (K.length : ℝ) →
      ∃ J, Sum.inr J ∈ Set.range p ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) =
          projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ∧
        projectedTube n Θ₁ Θ₂ φ J R = projectedTube n Θ₁ Θ₂ ψ K R) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T p L R =
      periodicStackEnlargement n Θ₁ Θ₂ ψ T q L R := by
  ext x
  rw [periodicEnlargement_mem_rows n Θ₁ Θ₂ φ T L R p x,
    periodicEnlargement_mem_rows n Θ₁ Θ₂ ψ T L R q x]
  have htube :
      (∃ J, Sum.inr J ∈ Set.range p ∧ L ≤ (J.length : ℝ) ∧
        x ∈ projectedTube n Θ₁ Θ₂ φ J R) ↔
      (∃ K, Sum.inr K ∈ Set.range q ∧ L ≤ (K.length : ℝ) ∧
        x ∈ projectedTube n Θ₁ Θ₂ ψ K R) := by
    constructor
    · rintro ⟨J, hp, hL, hx⟩
      obtain ⟨K, hq, hK, _, hEq⟩ := hforward J hp hL
      exact ⟨K, hq, hK, hEq ▸ hx⟩
    · rintro ⟨K, hq, hL, hx⟩
      obtain ⟨J, hp, hJ, _, hEq⟩ := hbackward K hq hL
      exact ⟨J, hp, hJ, hEq.symm ▸ hx⟩
  have htiles :
      (∃ J, Sum.inr J ∈ Set.range p ∧ L ≤ (J.length : ℝ) ∧
        x ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)) ↔
      (∃ K, Sum.inr K ∈ Set.range q ∧ L ≤ (K.length : ℝ) ∧
        x ∈ projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) := by
    constructor
    · rintro ⟨J, hp, hL, hx⟩
      obtain ⟨K, hq, hK, hEq, _⟩ := hforward J hp hL
      exact ⟨K, hq, hK, hEq ▸ hx⟩
    · rintro ⟨K, hq, hL, hx⟩
      obtain ⟨J, hp, hJ, hEq, _⟩ := hbackward K hq hL
      exact ⟨J, hp, hJ, hEq.symm ▸ hx⟩
  rw [htube, htiles]

end
end TiltedIsing.Impl.Interface
