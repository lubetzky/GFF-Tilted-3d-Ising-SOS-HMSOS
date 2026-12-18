-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBoundaryLayer
public import TiltedIsing.Impl.Lozenge.TorusExactSector
public import TiltedIsing.Impl.Lozenge.TorusLocality
public import TiltedIsing.Impl.Lozenge.TorusSectorIndex
public import TiltedIsing.Impl.Lozenge.TorusStabilizer
public import TiltedIsing.Impl.Lozenge.GeometryTube

/-!
# Projected tubes in the periodic witness construction

This file formalizes the projected-tube step of the proof of Proposition 3.10 [`prop:periodic-witness`]. A torus tile is recorded by its quotient black triangle
and orientation. The projection of a planar tube is an image, so the tube itself need not
project injectively.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Lozenge.TorusPatterns

noncomputable section

/-- A lozenge tile on the diagonal torus, encoded at its black triangle with its orientation
(the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
abbrev PeriodicTile (n Θ₁ Θ₂ : ℕ+) :=
  QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) × Fin 3

local instance periodicTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _

/-- Projection of a planar ordered lozenge edge to its torus black-triangle/orientation code.
The code forgets the chosen lift but retains the tile's orientation. -/
def projectPeriodicTile (n Θ₁ Θ₂ : ℕ+) (e : HexVertex × HexVertex) :
    PeriodicTile n Θ₁ Θ₂ :=
  (quotientHex (diagonalLattice n Θ₁ Θ₂) (if e.1.2 then e.1 else e.2),
    edgeOrientation e.1 e.2)

/-- The quotient of a planar tube. Taking the image allows distinct lifted tiles to coincide
on the torus (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def projectedTube (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (J : StraightRow) (R : ℝ) : Set (PeriodicTile n Θ₁ Θ₂) :=
  projectPeriodicTile n Θ₁ Θ₂ '' straightTube φ J R

/-- Tiles of the projected tube with the exceptional orientation of its lifted row. -/
def projectedExceptionalTube (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (J : StraightRow) (R : ℝ) : Set (PeriodicTile n Θ₁ Θ₂) :=
  {q ∈ projectedTube n Θ₁ Θ₂ φ J R |
    q.2 = rowExceptionalOrientation J.orientation J.direction}

/-- The exceptional tiles of a projected tube are exactly the projections of exceptional tiles
in its planar tube; in particular every such quotient tile has an exceptional preimage. -/
private theorem projectedExceptionalTube_eq_image (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (J : StraightRow) (R : ℝ) :
    projectedExceptionalTube n Θ₁ Θ₂ φ J R =
      projectPeriodicTile n Θ₁ Θ₂ '' exceptionalTubeTiles φ J R := by
  ext q
  constructor
  · rintro ⟨⟨e, he, hq⟩, hb⟩
    refine ⟨e, ⟨he, ?_⟩, hq⟩
    have hor : edgeOrientation e.1 e.2 = q.2 := by
      simpa [projectPeriodicTile] using congrArg Prod.snd hq
    exact hor.trans hb
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he.1, rfl⟩, he.2⟩

/-- Projection of a stack-cover piece to quotient tiles, retaining multiplicity only between
distinct pieces (the image removes duplicate lifts within a single row). -/
noncomputable def projectedPieceTiles (n Θ₁ Θ₂ : ℕ+)
    (p : StackCoverPiece) : Finset (PeriodicTile n Θ₁ Θ₂) := by
  classical
  cases p with
  | inl e => exact {projectPeriodicTile n Θ₁ Θ₂ e}
  | inr J => exact J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)

/-- The quotient triangles covered by a finite periodic tile pattern. -/
noncomputable def periodicPatternSupport (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  exact T.biUnion fun t => {t.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2}

/-- The row-length contribution of a stack-cover piece: a row contributes its length and a
singleton tile contributes `0`. The value on singletons is a Lean convention that is never used:
this length is summed only over `retainedRows`, which contains rows of length at least `L` and no
singletons. The proof of Proposition 3.6 [`prop:stack-witness`] instead treats a singleton as a row of
length one. -/
def stackPieceRowLength : StackCoverPiece → ℕ
  | .inl _ => 0
  | .inr J => J.length

private theorem projectedPieceMassBound {ι α : Type*} [Fintype ι] [DecidableEq α]
    (T : Finset α) (P : ι → Finset α) (C₀ : ℝ)
    (hsubset : ∀ i, P i ⊆ T)
    (hmult : ∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ P i).card : ℝ) ≤ C₀) :
    (∑ i, ((P i).card : ℝ)) ≤ C₀ * T.card := by
  classical
  have hdouble : (∑ i, (P i).card) =
      ∑ e ∈ T, (Finset.univ.filter fun i => e ∈ P i).card := by
    calc
      (∑ i, (P i).card) = ∑ i, ∑ e ∈ T, if e ∈ P i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hf : T.filter (fun e => e ∈ P i) = P i := by
          ext e
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hsubset i h, h⟩⟩
        rw [← Finset.sum_filter, hf]
        simp
      _ = ∑ e ∈ T, ∑ i, if e ∈ P i then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        simp
  calc
    (∑ i, ((P i).card : ℝ)) =
        ∑ e ∈ T, ((Finset.univ.filter fun i => e ∈ P i).card : ℝ) := by
          exact_mod_cast hdouble
    _ ≤ ∑ _e ∈ T, C₀ := Finset.sum_le_sum hmult
    _ = C₀ * T.card := by simp [mul_comm]

/-- Projected-tube bounds for a periodic stack cover
(the proof of Proposition 3.10 [`prop:periodic-witness`]). Every retained row is represented by its finite lift,
and its projected row is injective. The tube projection may identify tiles: its exceptional
orientation count is bounded by the planar straight-tube estimate. The cover multiplicity gives
the same total-row and `kL` estimates as in the plane. -/
theorem projectedTubes :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (R L B C₀ Csw m : ℝ)
        (hR : 2 ≤ R) (hL : 1 ≤ L) (hC₀ : 1 ≤ C₀)
        (hCsw : 0 < Csw) (hm : 1 ≤ m)
        (hLR : Csw * R ^ 2 ≤ L) (hBL : Csw * L ≤ B)
        (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
        (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
        (hφperiodic : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
        {ι : Type*} [Fintype ι]
        (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece),
        ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce
          (periodicPatternSupport n Θ₁ Θ₂ T : Set
            (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
        T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) →
        (Fintype.card ι : ℝ) ≤ C₀ * m →
        (∀ q ∈ T,
          ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ)
            ≤ C₀) →
        (∀ i J, pieces i = .inr J → (J.tiles : Set (HexVertex × HexVertex)) ⊆ φ) →
        (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set (HexVertex × HexVertex))) →
        B * m ≤ T.card →
        (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
          (∀ q, q ∈ projectedExceptionalTube n Θ₁ Θ₂ φ J R →
            ∃ e ∈ exceptionalTubeTiles φ J R,
              projectPeriodicTile n Θ₁ Θ₂ e = q) ∧
          ((projectedExceptionalTube n Θ₁ Θ₂ φ J R).encard : ENNReal) ≤
            ENNReal.ofReal (C * R ^ 2)) ∧
        ((retainedRows pieces L).card : ℝ) * L ≤
          C₀ * T.card ∧
        (∑ i ∈ retainedRows pieces L,
          (stackPieceRowLength (pieces i) : ℝ)) ≤ C₀ * T.card := by
  obtain ⟨C, hC, hstraight⟩ := straightTube_bound
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ R L B C₀ Csw m hR hL hC₀ hCsw hm hLR hBL φ hφ M
    _hφperiodic ι _ T pieces _hTconnected hcover _hpiecesCount hmult hpieces hrowInj _hmass
  classical
  let K := retainedRows pieces L
  let P := fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)
  have hsubset : ∀ i, P i ⊆ T := by
    intro i q hq
    rw [hcover]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩
  have htotal := projectedPieceMassBound T P C₀ hsubset (by
    intro q hq
    simpa [P] using hmult q hq)
  have hrowsum : (∑ i ∈ K, (stackPieceRowLength (pieces i) : ℝ)) ≤
      C₀ * T.card := by
    calc
      (∑ i ∈ K, (stackPieceRowLength (pieces i) : ℝ)) ≤
          ∑ i ∈ K, ((P i).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        change i ∈ retainedRows pieces L at hi
        cases hp : pieces i with
        | inl e => simp [K, retainedRows, hp] at hi
        | inr J =>
          have hinj := hrowInj i hi J hp
          have hcard : (P i).card = J.length := by
            have hfin : ∀ a ∈ J.tiles, ∀ b ∈ J.tiles,
                projectPeriodicTile n Θ₁ Θ₂ a = projectPeriodicTile n Θ₁ Θ₂ b → a = b := by
              intro a ha b hb hab
              exact hinj ha hb hab
            change (projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card = J.length
            rw [hp]
            simp only [projectedPieceTiles]
            rw [Finset.card_image_iff.mpr hfin, J.card_tiles]
          rw [hcard]
          simp [stackPieceRowLength, hp]
      _ ≤ ∑ i, ((P i).card : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (s := K) (fun i => Nat.cast_nonneg (α := ℝ) _)
      _ ≤ C₀ * T.card := htotal
  have hkl : (K.card : ℝ) * L ≤
      ∑ i ∈ K, (stackPieceRowLength (pieces i) : ℝ) := by
    calc
      (K.card : ℝ) * L = ∑ _i ∈ K, L := by simp
      _ ≤ ∑ i ∈ K, (stackPieceRowLength (pieces i) : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        change i ∈ retainedRows pieces L at hi
        cases hp : pieces i with
        | inl e => simp [K, retainedRows, hp] at hi
        | inr J =>
          have hret : L ≤ (J.length : ℝ) := by simpa [K, retainedRows, hp] using hi
          simpa [stackPieceRowLength, hp] using hret
  have htube : ∀ i ∈ K, ∀ J, pieces i = .inr J →
      (∀ q, q ∈ projectedExceptionalTube n Θ₁ Θ₂ φ J R →
        ∃ e ∈ exceptionalTubeTiles φ J R, projectPeriodicTile n Θ₁ Θ₂ e = q) ∧
      ((projectedExceptionalTube n Θ₁ Θ₂ φ J R).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2) := by
    intro i hi J hp
    have hJ := hpieces i J hp
    obtain ⟨b, hb, hexBound, _, _⟩ := hstraight R hR J φ hφ hJ
    have hexEq : exceptionalTubeTiles φ J R =
        {e ∈ straightTube φ J R | edgeOrientation e.1 e.2 = b} := by
      ext e
      simp only [exceptionalTubeTiles, Set.mem_setOf_eq]
      constructor
      · rintro ⟨he, heo⟩
        exact ⟨he, heo.trans hb.symm⟩
      · rintro ⟨he, heo⟩
        exact ⟨he, heo.trans hb⟩
    constructor
    · intro q hq
      rw [projectedExceptionalTube_eq_image] at hq
      exact hq
    · calc
        ((projectedExceptionalTube n Θ₁ Θ₂ φ J R).encard : ENNReal) =
            ((projectPeriodicTile n Θ₁ Θ₂ '' exceptionalTubeTiles φ J R).encard : ENNReal) := by
              rw [projectedExceptionalTube_eq_image]
        _ ≤ ((exceptionalTubeTiles φ J R).encard : ENNReal) := by
              exact_mod_cast Set.encard_image_le (projectPeriodicTile n Θ₁ Θ₂)
                (exceptionalTubeTiles φ J R)
        _ = (({e ∈ straightTube φ J R | edgeOrientation e.1 e.2 = b}.encard : ℕ∞) : ENNReal) := by
              rw [hexEq]
        _ ≤ ENNReal.ofReal (C * R ^ 2) := hexBound
  exact ⟨htube, hkl.trans hrowsum, hrowsum⟩

end

end TiltedIsing.Impl.Lozenge

end
