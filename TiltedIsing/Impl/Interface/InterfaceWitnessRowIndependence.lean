-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness

/-! # Dependence of the periodic witness on retained rows

The deterministic enlargement in the proof of Proposition 3.10 [`prop:periodic-witness`] depends on the cover through
its retained rows. This isolates the data that a chart transport must preserve;
it does not assert that the chosen SOS cover has this property.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

local instance witnessRowIndependenceTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A row tube depends on a row only through its tiles. -/
theorem interfaceStraightTube_eq_of_tiles_eq
    (φ : Set (HexVertex × HexVertex)) (J K : StraightRow) (R : ℝ)
    (h : J.tiles = K.tiles) : straightTube φ J R = straightTube φ K R := by
  simp only [straightTube, rowBallUnion, h]

/-- A row of length one is not retained when the length threshold exceeds one. -/
theorem interface_singletonRow_not_retained_of_one_lt
    {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece) (L : ℝ)
    (hL : 1 < L) (i : ι) (J : StraightRow)
    (hi : pieces i = .inr J) (hJ : J.length = 1) :
    i ∉ retainedRows pieces L := by
  simp only [retainedRows, Finset.mem_filter, Finset.mem_univ, true_and, hi, hJ]
  norm_num only [Nat.cast_one]
  exact not_le_of_gt hL

/-- When every row projects injectively and the threshold exceeds one, retention
is determined by the cardinality of the projected piece. In particular, the
choice between a singleton and a one-tile row cannot change retention. -/
theorem interface_retained_iff_projectedCard
    {n Θ₁ Θ₂ : ℕ+} {ι : Type*} [Fintype ι]
    (p : ι → StackCoverPiece) (L : ℝ) (hL : 1 < L)
    (hinj : ∀ i J, p i = Sum.inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) (i : ι) :
    i ∈ retainedRows p L ↔ L ≤ ((projectedPieceTiles n Θ₁ Θ₂ (p i)).card : ℝ) := by
  classical
  simp only [retainedRows, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hi : p i with
  | inl a => simp [hi, projectedPieceTiles, not_le_of_gt hL]
  | inr J =>
    simp only [projectedPieceTiles]
    rw [Finset.card_image_iff.mpr (hinj i J hi), J.card_tiles]

/-- Covers with equal projected pieces retain the same indices when their row
projections are injective and the threshold exceeds one. -/
theorem interface_retainedRows_eq_of_projectedPieces_eq
    {n Θ₁ Θ₂ : ℕ+} {ι : Type*} [Fintype ι]
    (p q : ι → StackCoverPiece) (L : ℝ) (hL : 1 < L)
    (hp : ∀ i J, p i = Sum.inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _))
    (hq : ∀ i J, q i = Sum.inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _))
    (heq : ∀ i, projectedPieceTiles n Θ₁ Θ₂ (p i) =
      projectedPieceTiles n Θ₁ Θ₂ (q i)) :
    retainedRows p L = retainedRows q L := by
  ext i
  rw [interface_retained_iff_projectedCard p L hL hp i,
    interface_retained_iff_projectedCard q L hL hq i, heq i]

end
end TiltedIsing.Impl.Interface
