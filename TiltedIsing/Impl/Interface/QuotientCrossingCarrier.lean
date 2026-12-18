-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.AlternatingCrossings
public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Lozenge.TorusMatching
public import TiltedIsing.Impl.Lozenge.TorusCardinality
public import TiltedIsing.Impl.Tetris.DotArrow
import Mathlib.Tactic

/-!
# Diagonal-line carrier for quotient crossing counts

The chart below gives the ordered cube and face sequence on a generic diagonal line through a
honeycomb triangle.  It reuses `plaquetteEdge`; each of the three consecutive faces in a
unit diagonal interval projects onto the same triangle.  This is the local carrier used in the
count in the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The quotient has `2 N₀` elementary triangles: two colours over the `N₀` diagonal-torus
sites (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem quotientHexVertex_card {n Θ₁ Θ₂ : ℕ+} :
    Nat.card (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
      2 * torusArea n Θ₁ Θ₂ := by
  classical
  change Nat.card (DiagonalTorus n Θ₁ Θ₂ × Bool) = _
  rw [Nat.card_prod, diagonalTorus_card]
  have hbool : Nat.card Bool = 2 := by simp
  rw [hbool]
  omega

/-- A cube on the diagonal fiber over a triangle coordinate. -/
def diagonalFiberCube (p : HexCoord) (k : ℤ) : Cube :=
  (p.1 + k, p.2 + k, k)

/-- The coordinate normal of the next face met by a generic diagonal line through a triangle.
Black and white triangles use the two opposite orders of the first two coordinate faces. -/
def diagonalFiberAxis (q : HexVertex) : Fin 3 → Fin 3 :=
  if q.2 then ![0, 1, 2] else ![1, 0, 2]

/-- The offset of the cube immediately before the `r`th face of a unit diagonal interval. -/
def diagonalFiberOffset (q : HexVertex) : Fin 3 → Cube :=
  if q.2 then ![0, TiltedIsing.unitVec 0,
    TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1]
  else ![0, TiltedIsing.unitVec 1,
    TiltedIsing.unitVec 1 + TiltedIsing.unitVec 0]

/-- The bond face met at position `r` on the interval at height `k`. -/
def diagonalFiberBond (q : HexVertex) (k : ℤ) (r : Fin 3) : Bond :=
  (diagonalFiberCube q.1 k + diagonalFiberOffset q r, diagonalFiberAxis q r)

/-- The three actual lattice faces met on one unit interval of a diagonal fiber, in traversal
order. -/
def diagonalFiberBondBlock (q : HexVertex) (k : ℤ) : List Bond :=
  [diagonalFiberBond q k 0, diagonalFiberBond q k 1, diagonalFiberBond q k 2]

/-- The occupied/vacant states on the two sides of every actual face in a diagonal block. -/
def diagonalFiberBondStateBlock (σ : Cube → Bool) (q : HexVertex) (k : ℤ) :
    List (Bool × Bool) :=
  (diagonalFiberBondBlock q k).map fun b =>
    (σ b.1, σ (b.1 + TiltedIsing.unitVec b.2))

/-- The ordered four cubes met across one unit interval of the diagonal fiber. -/
def diagonalFiberBlock (q : HexVertex) (k : ℤ) : List Cube :=
  [diagonalFiberCube q.1 k,
    diagonalFiberCube q.1 k + diagonalFiberOffset q 1,
    diagonalFiberCube q.1 k + diagonalFiberOffset q 2,
    diagonalFiberCube q.1 (k + 1)]

/-- The actual spin word in the four cubes crossed by one unit interval. -/
def diagonalFiberSpinBlock (σ : Cube → Bool) (q : HexVertex) (k : ℤ) : List Bool :=
  (diagonalFiberBlock q k).map σ

/-- Each successive face base is the previous cube's upper neighbor. -/
theorem diagonalFiberBlock_step (q : HexVertex) (k : ℤ) :
    diagonalFiberBlock q k =
      [diagonalFiberCube q.1 k,
       diagonalFiberCube q.1 k + TiltedIsing.unitVec (diagonalFiberAxis q 0),
       diagonalFiberCube q.1 k + TiltedIsing.unitVec (diagonalFiberAxis q 0) +
         TiltedIsing.unitVec (diagonalFiberAxis q 1),
       diagonalFiberCube q.1 (k + 1)] := by
  rcases q with ⟨p, color⟩
  cases color <;>
    simp [diagonalFiberBlock, diagonalFiberCube, diagonalFiberOffset,
      diagonalFiberAxis, TiltedIsing.unitVec, Prod.mk_add_mk] <;> omega

/-- The end cubes of the three faces in a diagonal block are exactly the three states after
the initial state in the block. Thus changes in the trace are precisely crossings of the
corresponding actual lattice faces (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem diagonalFiberSpinBlock_drop_eq_bondTargets (σ : Cube → Bool)
    (q : HexVertex) (k : ℤ) :
    (diagonalFiberSpinBlock σ q k).drop 1 =
      (diagonalFiberBondBlock q k).map
        (fun b => σ (b.1 + TiltedIsing.unitVec b.2)) := by
  rcases q with ⟨p, color⟩
  cases color <;>
    simp [diagonalFiberSpinBlock, diagonalFiberBlock, diagonalFiberCube,
      diagonalFiberBondBlock, diagonalFiberBond, diagonalFiberOffset,
      diagonalFiberAxis, TiltedIsing.unitVec, Prod.mk_add_mk] <;>
    congr 1 <;> ext <;> ring

/-- The source states of the three face incidences are exactly the first three cube states in
the diagonal block. Together with `diagonalFiberSpinBlock_drop_eq_bondTargets`, this identifies
every line sign change with the actual crossed plaquette face. -/
theorem diagonalFiberBondStateBlock_fst_eq_take (σ : Cube → Bool)
    (q : HexVertex) (k : ℤ) :
    (diagonalFiberBondStateBlock σ q k).map Prod.fst =
      (diagonalFiberSpinBlock σ q k).take 3 := by
  rcases q with ⟨p, color⟩
  cases color <;>
    simp [diagonalFiberBondStateBlock, diagonalFiberBondBlock, diagonalFiberBond,
      diagonalFiberSpinBlock, diagonalFiberBlock, diagonalFiberCube,
      diagonalFiberOffset, diagonalFiberAxis, TiltedIsing.unitVec,
      Prod.mk_add_mk]

/-- Positive sign changes on one diagonal interval are exactly the occupied-to-vacant faces in
its actual plaquette incidence list. -/
theorem diagonalFiberInterval_positiveFaces (σ : Cube → Bool) (q : HexVertex) (k : ℤ) :
    positiveCrossingCountFrom (σ (diagonalFiberCube q.1 k))
        ((diagonalFiberSpinBlock σ q k).drop 1) =
      ((diagonalFiberBondStateBlock σ q k).filter
        fun f => f.1 = true ∧ f.2 = false).length := by
  rcases q with ⟨p, color⟩
  cases color
  · cases h0 : σ (p.1 + k, p.2 + k, k) <;>
    cases h1 : σ (p.1 + k, p.2 + (k + 1), k) <;>
    cases h2 : σ (p.1 + (k + 1), p.2 + (k + 1), k) <;>
    cases h3 : σ (p.1 + (k + 1), p.2 + (k + 1), k + 1) <;>
      simp [positiveCrossingCountFrom, diagonalFiberBondStateBlock,
        diagonalFiberBondBlock, diagonalFiberBond, diagonalFiberSpinBlock,
        diagonalFiberBlock, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, TiltedIsing.unitVec, Prod.mk_add_mk, add_assoc,
        List.filter, h0, h1, h2, h3]
  · cases h0 : σ (p.1 + k, p.2 + k, k) <;>
    cases h1 : σ (p.1 + (k + 1), p.2 + k, k) <;>
    cases h2 : σ (p.1 + (k + 1), p.2 + (k + 1), k) <;>
    cases h3 : σ (p.1 + (k + 1), p.2 + (k + 1), k + 1) <;>
      simp [positiveCrossingCountFrom, diagonalFiberBondStateBlock,
        diagonalFiberBondBlock, diagonalFiberBond, diagonalFiberSpinBlock,
        diagonalFiberBlock, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, TiltedIsing.unitVec, Prod.mk_add_mk, add_assoc,
        List.filter, h0, h1, h2, h3]

/-- Negative sign changes on one diagonal interval are exactly the vacant-to-occupied faces in
its actual plaquette incidence list. -/
theorem diagonalFiberInterval_negativeFaces (σ : Cube → Bool) (q : HexVertex) (k : ℤ) :
    negativeCrossingCountFrom (σ (diagonalFiberCube q.1 k))
        ((diagonalFiberSpinBlock σ q k).drop 1) =
      ((diagonalFiberBondStateBlock σ q k).filter
        fun f => f.1 = false ∧ f.2 = true).length := by
  rcases q with ⟨p, color⟩
  cases color
  · cases h0 : σ (p.1 + k, p.2 + k, k) <;>
    cases h1 : σ (p.1 + k, p.2 + (k + 1), k) <;>
    cases h2 : σ (p.1 + (k + 1), p.2 + (k + 1), k) <;>
    cases h3 : σ (p.1 + (k + 1), p.2 + (k + 1), k + 1) <;>
      simp [negativeCrossingCountFrom, diagonalFiberBondStateBlock,
        diagonalFiberBondBlock, diagonalFiberBond, diagonalFiberSpinBlock,
        diagonalFiberBlock, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, TiltedIsing.unitVec, Prod.mk_add_mk, add_assoc,
        List.filter, h0, h1, h2, h3]
  · cases h0 : σ (p.1 + k, p.2 + k, k) <;>
    cases h1 : σ (p.1 + (k + 1), p.2 + k, k) <;>
    cases h2 : σ (p.1 + (k + 1), p.2 + (k + 1), k) <;>
    cases h3 : σ (p.1 + (k + 1), p.2 + (k + 1), k + 1) <;>
      simp [negativeCrossingCountFrom, diagonalFiberBondStateBlock,
        diagonalFiberBondBlock, diagonalFiberBond, diagonalFiberSpinBlock,
        diagonalFiberBlock, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, TiltedIsing.unitVec, Prod.mk_add_mk, add_assoc,
        List.filter, h0, h1, h2, h3]

/-- The third coordinate step closes the interval at the next diagonal cube. -/
theorem diagonalFiberBlock_end (q : HexVertex) (k : ℤ) :
    (diagonalFiberCube q.1 k + diagonalFiberOffset q 2) +
      TiltedIsing.unitVec (diagonalFiberAxis q 2) = diagonalFiberCube q.1 (k + 1) := by
  rcases q with ⟨p, color⟩
  cases color <;>
    simp [diagonalFiberCube, diagonalFiberOffset, diagonalFiberAxis,
      TiltedIsing.unitVec, Prod.mk_add_mk] <;> omega

/-- The bond at every position in a diagonal block projects to the triangle carrying the line.
The projection is the existing honeycomb plaquette edge. -/
theorem diagonalFiberBond_projects_to_triangle (q : HexVertex) (k : ℤ) (r : Fin 3) :
    let e := plaquetteEdge (diagonalFiberBond q k r).1 (diagonalFiberBond q k r).2
    q = e.1 ∨ q = e.2 := by
  rcases q with ⟨⟨x, y⟩, color⟩
  cases color
  · fin_cases r
    · right
      simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, whiteVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec, diagProj] <;> omega

    · right
      simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, whiteVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec, diagProj] <;> omega
    · right
      simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, whiteVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec, diagProj] <;> omega
  · fin_cases r
    · left
      simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, blackVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec, diagProj] <;> omega
    · left
      simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, blackVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec, diagProj] <;> omega
    · left
      simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, blackVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec, diagProj] <;> omega

/-- Every bond has exactly one occurrence on the diagonal fiber over its black projected
triangle. The coordinate is the bond's third coordinate, and the position is determined by
the face normal (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem diagonalFiberBond_unique_black_incidence (b : Bond) :
    ∃! kr : ℤ × Fin 3,
      diagonalFiberBond (plaquetteEdge b.1 b.2).1 kr.1 kr.2 = b := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i
  · refine ⟨(z, 0), ?_, ?_⟩
    · simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, diagProj, blackVertex,
        TiltedIsing.unitVec] <;> omega
    · rintro ⟨k, r⟩ hk
      fin_cases r <;>
        simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
          diagonalFiberAxis, plaquetteEdge, diagProj, blackVertex,
          TiltedIsing.unitVec] at hk ⊢ <;> omega
  · refine ⟨(z, 1), ?_, ?_⟩
    · simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, diagProj, blackVertex,
        TiltedIsing.unitVec] <;> omega
    · rintro ⟨k, r⟩ hk
      fin_cases r <;>
        simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
          diagonalFiberAxis, plaquetteEdge, diagProj, blackVertex,
          TiltedIsing.unitVec] at hk ⊢ <;> omega
  · refine ⟨(z, 2), ?_, ?_⟩
    · simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, diagProj, blackVertex,
        TiltedIsing.unitVec] <;> omega
    · rintro ⟨k, r⟩ hk
      fin_cases r <;>
        simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
          diagonalFiberAxis, plaquetteEdge, diagProj, blackVertex,
          TiltedIsing.unitVec] at hk ⊢ <;> omega

/-- Every bond has exactly one occurrence on the diagonal fiber over its white projected
triangle. Together with `diagonalFiberBond_unique_black_incidence`, this gives the two distinct
triangle incidences of every face (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem diagonalFiberBond_unique_white_incidence (b : Bond) :
    ∃! kr : ℤ × Fin 3,
      diagonalFiberBond (plaquetteEdge b.1 b.2).2 kr.1 kr.2 = b := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i
  · refine ⟨(z, 1), ?_, ?_⟩
    · simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, diagProj, whiteVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec] <;> omega
    · rintro ⟨k, r⟩ hk
      fin_cases r <;>
        simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
          diagonalFiberAxis, plaquetteEdge, diagProj, whiteVertex, honeycombNeighborCoord,
          TiltedIsing.unitVec] at hk ⊢ <;> omega
  · refine ⟨(z, 0), ?_, ?_⟩
    · simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, diagProj, whiteVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec] <;> omega
    · rintro ⟨k, r⟩ hk
      fin_cases r <;>
        simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
          diagonalFiberAxis, plaquetteEdge, diagProj, whiteVertex, honeycombNeighborCoord,
          TiltedIsing.unitVec] at hk ⊢ <;> omega
  · refine ⟨(z, 2), ?_, ?_⟩
    · simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
        diagonalFiberAxis, plaquetteEdge, diagProj, whiteVertex, honeycombNeighborCoord,
        TiltedIsing.unitVec] <;> omega
    · rintro ⟨k, r⟩ hk
      fin_cases r <;>
        simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
          diagonalFiberAxis, plaquetteEdge, diagProj, whiteVertex, honeycombNeighborCoord,
          TiltedIsing.unitVec] at hk ⊢ <;> omega

/-- Every face met by the diagonal fiber over a quotient triangle is incident to that same
quotient triangle under the existing honeycomb quotient map.  This is the quotient form of the
local face-incidence statement in the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. -/
theorem diagonalFiberBond_projects_to_quotientTriangle {n Θ₁ Θ₂ : ℕ+}
    (q : HexVertex) (k : ℤ) (r : Fin 3) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) q =
        quotientHex (diagonalLattice n Θ₁ Θ₂)
          (plaquetteEdge (diagonalFiberBond q k r).1 (diagonalFiberBond q k r).2).1 ∨
      quotientHex (diagonalLattice n Θ₁ Θ₂) q =
        quotientHex (diagonalLattice n Θ₁ Θ₂)
          (plaquetteEdge (diagonalFiberBond q k r).1 (diagonalFiberBond q k r).2).2 := by
  rcases diagonalFiberBond_projects_to_triangle q k r with h | h
  · exact Or.inl (congrArg (quotientHex (diagonalLattice n Θ₁ Θ₂)) h)
  · exact Or.inr (congrArg (quotientHex (diagonalLattice n Θ₁ Θ₂)) h)

/-- The two quotient triangles incident to a lattice face, with no multiplicity hidden by a
fundamental-domain choice. -/
noncomputable def quotientPlaquetteTriangles {n Θ₁ Θ₂ : ℕ+} (b : Bond) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  exact {quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).1,
    quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).2}

/-- A face has two distinct quotient triangle incidences; distinctness follows from
looplessness of the honeycomb quotient (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem quotientPlaquetteTriangles_card {n Θ₁ Θ₂ : ℕ+} (b : Bond) :
    (quotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) b).card = 2 := by
  have hadj : (quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).2) := by
    exact (quotientHoneycomb_adj_iff (diagonalLattice n Θ₁ Θ₂)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).2)).2
      ⟨(plaquetteEdge b.1 b.2).1, (plaquetteEdge b.1 b.2).2, rfl, rfl,
        plaquetteEdge_adj b.1 b.2⟩
  have hneq : quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).1 ≠
      quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge b.1 b.2).2 := by
    intro heq
    rw [heq] at hadj
    exact (quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).loopless.1 _ hadj
  simp [quotientPlaquetteTriangles, hneq]

/-- A finite spin trace is the concatenation of the actual states on consecutive diagonal
intervals. -/
def diagonalFiberTrace (σ : Cube → Bool) (q : HexVertex) (k₀ : ℤ) (length : ℕ) : List Bool :=
  (List.range length).flatMap fun j =>
    ((diagonalFiberSpinBlock σ q (k₀ + j)).drop 1)

/-- The actual ordered face-state incidences along a finite diagonal fiber trace. Each entry is
the pair of spins on the two cubes separated by the corresponding bond. -/
def diagonalFiberBondStateTrace (σ : Cube → Bool) (q : HexVertex)
    (k₀ : ℤ) (length : ℕ) : List (Bool × Bool) :=
  (List.range length).flatMap fun j => diagonalFiberBondStateBlock σ q (k₀ + j)

/-- The representative of a triangle in the diagonal honeycomb quotient.  The colour
coordinate is retained, while the translation coordinate is chosen with the existing quotient
representative (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
noncomputable def quotientDiagonalFiberRepresentative {n Θ₁ Θ₂ : ℕ+}
    (q : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : HexVertex :=
  quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) q

private theorem crossingLastState_append (initial : Bool) (xs ys : List Bool) :
    crossingLastState initial (xs ++ ys) =
      crossingLastState (crossingLastState initial xs) ys := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih => simp [crossingLastState, ih]

private theorem positiveCrossingCountFrom_append (initial : Bool) (xs ys : List Bool) :
    positiveCrossingCountFrom initial (xs ++ ys) =
      positiveCrossingCountFrom initial xs +
        positiveCrossingCountFrom (crossingLastState initial xs) ys := by
  induction xs generalizing initial with
  | nil => simp [positiveCrossingCountFrom, crossingLastState]
  | cons x xs ih => simp [positiveCrossingCountFrom, crossingLastState, ih, Nat.add_assoc]

private theorem negativeCrossingCountFrom_append (initial : Bool) (xs ys : List Bool) :
    negativeCrossingCountFrom initial (xs ++ ys) =
      negativeCrossingCountFrom initial xs +
        negativeCrossingCountFrom (crossingLastState initial xs) ys := by
  induction xs generalizing initial with
  | nil => simp [negativeCrossingCountFrom, crossingLastState]
  | cons x xs ih => simp [negativeCrossingCountFrom, crossingLastState, ih, Nat.add_assoc]

/-- The last state of the actual finite fiber trace is its actual upper endpoint, for either
starting spin. -/
theorem diagonalFiberTrace_lastFrom (σ : Cube → Bool) (q : HexVertex)
    (k₀ : ℤ) (length : ℕ) :
    crossingLastState (σ (diagonalFiberCube q.1 k₀))
        (diagonalFiberTrace σ q k₀ length) =
      σ (diagonalFiberCube q.1 (k₀ + length)) := by
  induction length with
  | zero => simp [diagonalFiberTrace, crossingLastState]
  | succ n ih =>
      have htrace : diagonalFiberTrace σ q k₀ (n + 1) =
          diagonalFiberTrace σ q k₀ n ++
            (diagonalFiberSpinBlock σ q (k₀ + n)).drop 1 := by
        simp [diagonalFiberTrace, List.range_succ, List.flatMap_append]
      rw [htrace, crossingLastState_append, ih]
      simp [crossingLastState, diagonalFiberSpinBlock, diagonalFiberBlock,
        diagonalFiberCube, Nat.cast_add, add_assoc]

/-- The last spin in a finite diagonal trace is the actual spin at its upper endpoint. -/
theorem diagonalFiberTrace_last (σ : Cube → Bool) (q : HexVertex) (k₀ : ℤ) (length : ℕ)
    (hstart : true = σ (diagonalFiberCube q.1 k₀)) :
    crossingLastState true (diagonalFiberTrace σ q k₀ length) =
      σ (diagonalFiberCube q.1 (k₀ + length)) := by
  induction length with
  | zero =>
      change true = σ (diagonalFiberCube q.1 (k₀ + 0))
      simpa only [add_zero] using hstart
  | succ n ih =>
      have htrace : diagonalFiberTrace σ q k₀ (n + 1) =
          diagonalFiberTrace σ q k₀ n ++
            (diagonalFiberSpinBlock σ q (k₀ + n)).drop 1 := by
        simp [diagonalFiberTrace, List.range_succ, List.flatMap_append]
      rw [htrace, crossingLastState_append, ih]
      simp [crossingLastState, diagonalFiberSpinBlock, diagonalFiberBlock,
        diagonalFiberCube, Nat.cast_add, add_assoc]

/-- Positive sign changes in a finite actual fiber trace are in bijection with its occupied-to-
vacant face incidences. The list is built from the actual bonds, rather than an abstract
crossing word. -/
theorem diagonalFiberTrace_positiveFaceIncidences (σ : Cube → Bool) (q : HexVertex)
    (k₀ : ℤ) (length : ℕ) :
    positiveCrossingCountFrom (σ (diagonalFiberCube q.1 k₀))
        (diagonalFiberTrace σ q k₀ length) =
      ((diagonalFiberBondStateTrace σ q k₀ length).filter
        fun f => f.1 = true ∧ f.2 = false).length := by
  induction length with
  | zero => simp [diagonalFiberTrace, diagonalFiberBondStateTrace, positiveCrossingCountFrom]
  | succ n ih =>
      have htrace : diagonalFiberTrace σ q k₀ (n + 1) =
          diagonalFiberTrace σ q k₀ n ++
            (diagonalFiberSpinBlock σ q (k₀ + n)).drop 1 := by
        simp [diagonalFiberTrace, List.range_succ, List.flatMap_append]
      have hfaces : diagonalFiberBondStateTrace σ q k₀ (n + 1) =
          diagonalFiberBondStateTrace σ q k₀ n ++
            diagonalFiberBondStateBlock σ q (k₀ + n) := by
        simp [diagonalFiberBondStateTrace, List.range_succ, List.flatMap_append]
      rw [htrace, positiveCrossingCountFrom_append, ih,
        diagonalFiberTrace_lastFrom, diagonalFiberInterval_positiveFaces, hfaces]
      simp [List.filter_append]

/-- Negative sign changes in a finite actual fiber trace are in bijection with its vacant-to-
occupied face incidences. -/
theorem diagonalFiberTrace_negativeFaceIncidences (σ : Cube → Bool) (q : HexVertex)
    (k₀ : ℤ) (length : ℕ) :
    negativeCrossingCountFrom (σ (diagonalFiberCube q.1 k₀))
        (diagonalFiberTrace σ q k₀ length) =
      ((diagonalFiberBondStateTrace σ q k₀ length).filter
        fun f => f.1 = false ∧ f.2 = true).length := by
  induction length with
  | zero => simp [diagonalFiberTrace, diagonalFiberBondStateTrace, negativeCrossingCountFrom]
  | succ n ih =>
      have htrace : diagonalFiberTrace σ q k₀ (n + 1) =
          diagonalFiberTrace σ q k₀ n ++
            (diagonalFiberSpinBlock σ q (k₀ + n)).drop 1 := by
        simp [diagonalFiberTrace, List.range_succ, List.flatMap_append]
      have hfaces : diagonalFiberBondStateTrace σ q k₀ (n + 1) =
          diagonalFiberBondStateTrace σ q k₀ n ++
            diagonalFiberBondStateBlock σ q (k₀ + n) := by
        simp [diagonalFiberBondStateTrace, List.range_succ, List.flatMap_append]
      rw [htrace, negativeCrossingCountFrom_append, ih,
        diagonalFiberTrace_lastFrom, diagonalFiberInterval_negativeFaces, hfaces]
      simp [List.filter_append]

private theorem crossingWordFrom_empty_last (initial : Bool) (states : List Bool)
    (hempty : interfaceCrossingWordFrom initial states = []) :
    crossingLastState initial states = initial := by
  induction states generalizing initial with
  | nil => rfl
  | cons next rest ih =>
      by_cases hsame : initial = next
      · subst next
        apply ih
        simpa [interfaceCrossingWordFrom] using hempty
      · simp [interfaceCrossingWordFrom, hsame] at hempty

private theorem crossingWordFrom_last (initial : Bool) (states : List Bool)
    (hne : interfaceCrossingWordFrom initial states ≠ []) :
    (interfaceCrossingWordFrom initial states).getLast? =
      some (interfaceCrossingSign !(crossingLastState initial states)) := by
  induction states generalizing initial with
  | nil => simp [interfaceCrossingWordFrom] at hne
  | cons next rest ih =>
      by_cases hsame : initial = next
      · subst initial
        have hneTail : interfaceCrossingWordFrom next rest ≠ [] := by
          simpa [interfaceCrossingWordFrom] using hne
        simpa [interfaceCrossingWordFrom, crossingLastState] using ih next hneTail
      · cases htail : interfaceCrossingWordFrom next rest with
        | nil =>
            have hfinal : crossingLastState next rest = next :=
              crossingWordFrom_empty_last next rest htail
            have hlast : interfaceCrossingSign initial =
                interfaceCrossingSign !(crossingLastState next rest) := by
              rw [hfinal]
              cases initial <;> cases next <;> simp_all [interfaceCrossingSign]
            simpa [interfaceCrossingWordFrom, hsame, htail, crossingLastState,
              hlast]
        | cons first tail =>
            have hneTail : interfaceCrossingWordFrom next rest ≠ [] := by
              simpa [htail]
            have hlast := ih next hneTail
            rw [htail] at hlast
            simpa [interfaceCrossingWordFrom, hsame, htail, crossingLastState] using hlast

/-- The finite diagonal fiber word of an actual cube configuration has alternating crossings,
beginning and ending with a positive crossing when its endpoints are the occupied and vacant
ends (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem diagonalFiberTrace_crossings_start_end_positive (σ : Cube → Bool) (q : HexVertex)
    (k₀ : ℤ) (length : ℕ)
    (hstart : σ (diagonalFiberCube q.1 k₀) = true)
    (hfinish : σ (diagonalFiberCube q.1 (k₀ + length)) = false) :
    InterfaceCrossingWordAlternates
        (interfaceCrossingWordFrom true (diagonalFiberTrace σ q k₀ length)) ∧
      (interfaceCrossingWordFrom true (diagonalFiberTrace σ q k₀ length)).head? =
        some .positive ∧
      (interfaceCrossingWordFrom true (diagonalFiberTrace σ q k₀ length)).getLast? =
        some .positive := by
  have hend : crossingLastState true (diagonalFiberTrace σ q k₀ length) = false := by
    calc
      crossingLastState true (diagonalFiberTrace σ q k₀ length) =
          σ (diagonalFiberCube q.1 (k₀ + length)) :=
        diagonalFiberTrace_last σ q k₀ length hstart.symm
      _ = false := hfinish
  have hword : interfaceCrossingWordFrom true (diagonalFiberTrace σ q k₀ length) ≠ [] := by
    intro hempty
    have hlast := crossingWordFrom_empty_last true (diagonalFiberTrace σ q k₀ length) hempty
    rw [hend] at hlast
    cases hlast
  have hhead := interfaceCrossingWordFrom_head true (diagonalFiberTrace σ q k₀ length) hword
  have hlast := crossingWordFrom_last true (diagonalFiberTrace σ q k₀ length) hword
  refine ⟨interfaceCrossingWordFrom_alternates true _, ?_, ?_⟩
  · simpa [interfaceCrossingSign] using hhead
  · simpa [hend, interfaceCrossingSign] using hlast

/-- The actual line word has one more positive than negative crossing when it begins in the
occupied lower end and ends in the vacant upper end (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem diagonalFiberTrace_crossingCount (σ : Cube → Bool) (q : HexVertex)
    (k₀ : ℤ) (length : ℕ)
    (hstart : σ (diagonalFiberCube q.1 k₀) = true)
    (hfinish : σ (diagonalFiberCube q.1 (k₀ + length)) = false) :
    positiveCrossingCountFrom true (diagonalFiberTrace σ q k₀ length) =
      negativeCrossingCountFrom true (diagonalFiberTrace σ q k₀ length) + 1 := by
  apply diagonalLine_crossingCount
  exact diagonalFiberTrace_last σ q k₀ length hstart.symm ▸ hfinish

/-- The actual spin word on every quotient diagonal fiber has one more positive than
negative crossing.  The representative is selected from the quotient class, and the finite
word is cut between the two tails supplied by `HasEnds`; it uses no abstract crossing-balance
assumption (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem quotientDiagonalFiberTrace_crossingCount {n Θ₁ Θ₂ : ℕ+}
    (σ : Cube → Bool)
    (hends : ∀ p : HexCoord, HasEnds (fun k : ℤ => σ (diagonalFiberCube p k)))
    (q : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    ∃ k₀ : ℤ, ∃ length : ℕ,
      positiveCrossingCountFrom true
          (diagonalFiberTrace σ (quotientDiagonalFiberRepresentative q) k₀ length) =
        negativeCrossingCountFrom true
          (diagonalFiberTrace σ (quotientDiagonalFiberRepresentative q) k₀ length) + 1 := by
  classical
  let p := quotientDiagonalFiberRepresentative q
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := hends p.1
  let k₀ := lo - 1
  let k₁ := max hi k₀
  let length : ℕ := Int.toNat (k₁ - k₀)
  have hk₀ : k₀ < lo := by dsimp [k₀]; omega
  have hstart : σ (diagonalFiberCube p.1 k₀) = true := hlo k₀ hk₀
  have hk₁ : hi ≤ k₁ := by dsimp [k₁]; exact le_max_left _ _
  have hfinish : σ (diagonalFiberCube p.1 k₁) = false := hhi k₁ hk₁
  have hnonneg : 0 ≤ k₁ - k₀ := by dsimp [k₁, k₀]; omega
  have hlength : (length : ℤ) = k₁ - k₀ := by
    simp [length, Int.toNat_of_nonneg hnonneg]
  have hendpoint : k₀ + (length : ℤ) = k₁ := by omega
  refine ⟨k₀, length, ?_⟩
  simpa [p, hendpoint] using
    diagonalFiberTrace_crossingCount σ p k₀ length hstart (by simpa [hendpoint] using hfinish)

/-- On every quotient diagonal fiber the actual trace has alternating crossing orientations,
starting and ending positive (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem quotientDiagonalFiberTrace_crossings_start_end_positive {n Θ₁ Θ₂ : ℕ+}
    (σ : Cube → Bool)
    (hends : ∀ p : HexCoord, HasEnds (fun k : ℤ => σ (diagonalFiberCube p k)))
    (q : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    ∃ k₀ : ℤ, ∃ length : ℕ,
      InterfaceCrossingWordAlternates
        (interfaceCrossingWordFrom true
          (diagonalFiberTrace σ (quotientDiagonalFiberRepresentative q) k₀ length)) ∧
      (interfaceCrossingWordFrom true
        (diagonalFiberTrace σ (quotientDiagonalFiberRepresentative q) k₀ length)).head? =
          some .positive ∧
      (interfaceCrossingWordFrom true
        (diagonalFiberTrace σ (quotientDiagonalFiberRepresentative q) k₀ length)).getLast? =
          some .positive := by
  classical
  let p := quotientDiagonalFiberRepresentative q
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := hends p.1
  let k₀ := lo - 1
  let k₁ := max hi k₀
  let length : ℕ := Int.toNat (k₁ - k₀)
  have hk₀ : k₀ < lo := by dsimp [k₀]; omega
  have hstart : σ (diagonalFiberCube p.1 k₀) = true := hlo k₀ hk₀
  have hk₁ : hi ≤ k₁ := by dsimp [k₁]; exact le_max_left _ _
  have hfinish : σ (diagonalFiberCube p.1 k₁) = false := hhi k₁ hk₁
  have hnonneg : 0 ≤ k₁ - k₀ := by dsimp [k₁, k₀]; omega
  have hlength : (length : ℤ) = k₁ - k₀ := by
    simp [length, Int.toNat_of_nonneg hnonneg]
  have hendpoint : k₀ + (length : ℤ) = k₁ := by omega
  refine ⟨k₀, length, ?_⟩
  simpa [p, hendpoint] using
    diagonalFiberTrace_crossings_start_end_positive σ p k₀ length hstart
      (by simpa [hendpoint] using hfinish)

/-- A Boolean line that is vacant at a lower index and occupied at a higher index has a
vacant-to-occupied step between them. -/
theorem exists_false_true_step_of_ordered_endpoints (f : ℤ → Bool) {a b : ℤ}
    (hab : a < b) (ha : f a = false) (hb : f b = true) :
    ∃ k, a ≤ k ∧ k < b ∧ f k = false ∧ f (k + 1) = true := by
  classical
  let S := (Finset.Icc (a + 1) b).filter fun k => f k = true
  have hbS : b ∈ S := by
    simp [S, hb]
    omega
  have hS : S.Nonempty := ⟨b, hbS⟩
  let k := S.min' hS
  have hkS : k ∈ S := Finset.min'_mem S hS
  have hkIcc : k ∈ Finset.Icc (a + 1) b := (Finset.mem_filter.mp hkS).1
  have hfk : f k = true := (Finset.mem_filter.mp hkS).2
  have hka : a + 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  have hkb : k ≤ b := (Finset.mem_Icc.mp hkIcc).2
  have hprev : f (k - 1) = false := by
    cases hprev : f (k - 1) with
    | false => rfl
    | true =>
        have hlow : a + 1 ≤ k - 1 := by
          by_contra hnot
          have hEq : k - 1 = a := by omega
          rw [hEq, ha] at hprev
          cases hprev
        have hmem : k - 1 ∈ S := by
          apply Finset.mem_filter.mpr
          constructor
          · rw [Finset.mem_Icc]
            exact ⟨hlow, by omega⟩
          · exact hprev
        have hmin := S.min'_le (k - 1) hmem
        omega
  refine ⟨k - 1, ?_, ?_, hprev, ?_⟩
  · omega
  · omega
  · simpa using hfk

/-- The local implication at a triangle outside the removed pattern, the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]: if the
reference stepped surface's positive face remains a positive face of the changed configuration,
then any spin difference on that diagonal line forces a negative face crossing on the same line.
The two hypotheses on the retained face encode that the reference face was not removed. -/
theorem diagonalFiber_negativeFace_exists_of_retainedReference_and_changed
    (σ reference : Cube → Bool) (p : HexCoord) (kref j : ℤ)
    (href : ∀ k, reference (diagonalFiberCube p k) = true ↔ k ≤ kref)
    (hret₀ : σ (diagonalFiberCube p kref) = true)
    (hret₁ : σ (diagonalFiberCube p (kref + 1)) = false)
    (hchanged : σ (diagonalFiberCube p j) ≠ reference (diagonalFiberCube p j)) :
    ∃ k, σ (diagonalFiberCube p k) = false ∧
      σ (diagonalFiberCube p (k + 1)) = true := by
  have hrefj := href j
  by_cases hj : j ≤ kref
  · have hreference : reference (diagonalFiberCube p j) = true := hrefj.mpr hj
    have hfalse : σ (diagonalFiberCube p j) = false := by
      have hne := hchanged
      rw [hreference] at hne
      cases hσ : σ (diagonalFiberCube p j) <;> simp_all
    have hjk : j < kref := by
      by_contra hnot
      have : j = kref := by omega
      subst j
      rw [hret₀] at hfalse
      cases hfalse
    obtain ⟨k, hkleft, hkr, hfk, hfk1⟩ :=
      exists_false_true_step_of_ordered_endpoints
        (fun k => σ (diagonalFiberCube p k)) hjk hfalse hret₀
    exact ⟨k, hfk, hfk1⟩
  · have hj' : kref + 1 ≤ j := by omega
    have hreference : reference (diagonalFiberCube p j) = false := by
      have hnot : ¬ j ≤ kref := by omega
      have hiff := hrefj
      cases hval : reference (diagonalFiberCube p j) <;> simp_all
    have htrue : σ (diagonalFiberCube p j) = true := by
      have hne := hchanged
      rw [hreference] at hne
      cases hσ : σ (diagonalFiberCube p j) <;> simp_all
    have hjk : kref + 1 < j := by
      by_contra hnot
      have : j = kref + 1 := by omega
      subst j
      rw [hret₁] at htrue
      cases htrue
    obtain ⟨k, hkleft, hkr, hfk, hfk1⟩ :=
      exists_false_true_step_of_ordered_endpoints
        (fun k => σ (diagonalFiberCube p k)) hjk hret₁ htrue
    refine ⟨k, ?_, ?_⟩
    · simpa [add_assoc] using hfk
    · simpa [add_assoc] using hfk1

end TiltedIsing.Impl.Interface

end
