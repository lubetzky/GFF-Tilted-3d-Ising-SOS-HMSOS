-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Lozenge.GeometryBoundary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lozenge geometry in diagonal-plane coordinates

The coordinates and metric here follow §2 [`sec:tetris`], and §3.1,
§3.1.2 [`sec:fattening`].  A point with coordinates `t = (x₁-x₃,x₂-x₃)` is represented by its orthogonal
projection to the plane perpendicular to `(1,1,1)`.  The displayed quadratic form is therefore
the ordinary Euclidean squared distance in that plane.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- A real point in the lattice-coordinate chart on the diagonal plane. -/
abbrev DiagonalPoint := ℝ × ℝ

/-- Orthogonal projection to the diagonal plane `x₁+x₂+x₃=0`, as in §2 [`sec:tetris`]. -/
noncomputable def diagonalProjection111 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => x i - (∑ j : Fin 3, x j) / 3

/-- The difference coordinates `(x₁-x₃,x₂-x₃)` used to identify projected points with `ℝ²`
(§2 [`sec:tetris`]). -/
def diagonalCoordinates (x : Fin 3 → ℝ) : DiagonalPoint :=
  (x 0 - x 2, x 1 - x 2)

/-- Squared Euclidean distance in diagonal coordinates.  The quadratic form is induced by the
orthogonal projection `Υ` in §2 [`sec:tetris`]. -/
noncomputable def triangularDistanceSq (p q : DiagonalPoint) : ℝ :=
  (2 / 3) * ((p.1 - q.1) ^ 2 - (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2)

/-- The projection preserves the two difference coordinates. -/
theorem diagonalCoordinates_projection (x : Fin 3 → ℝ) :
    diagonalCoordinates (diagonalProjection111 x) = diagonalCoordinates x := by
  simp [diagonalCoordinates, diagonalProjection111]

/-- Derivation of the triangular metric from the Euclidean norm after applying `Υ`.
The factor `2/3` and the cross term `-xy` come from subtracting the common coordinate average.
See §2 [`sec:tetris`]. -/
theorem triangularDistanceSq_eq_projection (x y : Fin 3 → ℝ) :
    triangularDistanceSq (diagonalCoordinates x) (diagonalCoordinates y) =
      ∑ i : Fin 3,
        (diagonalProjection111 x i - diagonalProjection111 y i) ^ 2 := by
  simp [Fin.sum_univ_succ, triangularDistanceSq, diagonalCoordinates,
    diagonalProjection111]
  ring_nf

/-- The Euclidean ball of radius `r` in the diagonal plane, expressed in `t`-coordinates. -/
def triangularBall (c : DiagonalPoint) (r : ℝ) : Set DiagonalPoint :=
  {p | 0 < r ∧ triangularDistanceSq p c < r ^ 2}

/-- A union of equal-radius Euclidean balls in the diagonal plane, represented in `t`-coordinates.
See §3.1.2 [`sec:fattening`]. -/
def triangularBallUnion (centers : Set DiagonalPoint) (r : ℝ) : Set DiagonalPoint :=
  {p | ∃ c ∈ centers, p ∈ triangularBall c r}

/-- Euclidean area in the diagonal plane, expressed in the triangular lattice chart.  The
Jacobian is `1/√3`, since the two projected coordinate vectors have Gram matrix
`((2/3,-1/3),(-1/3,2/3))`; this is the planar area measure. -/
noncomputable def diagonalArea (A : Set DiagonalPoint) : ENNReal :=
  ENNReal.ofReal (1 / Real.sqrt 3) * MeasureTheory.volume A

/-- The source's `(ε,r)`-fat property for planar sets (§3.1.2 [`sec:fattening`]): the set is the union of a union of radius-`r` balls and an exceptional part whose
area is at most an `ε` fraction of the total area. -/
def IsFat (W : Set DiagonalPoint) (ε r : {x : ℝ // (0 : ℝ) < x}) : Prop :=
  ∃ Wf Wboundary : Set DiagonalPoint,
    W = Wf ∪ Wboundary ∧
      (∃ centers : Set DiagonalPoint, Wf = triangularBallUnion centers r.1) ∧
      diagonalArea Wboundary ≤ ENNReal.ofReal ε.1 * diagonalArea W

/-- The lattice chart on vertices, using the same `HexCoord` as the honeycomb
(§2 [`sec:tetris`]). -/
def latticePoint (p : HexCoord) : DiagonalPoint := (p.1, p.2)

/-- The closed elementary triangle indexed by a honeycomb vertex. The black triangle
`B(a,b)` has vertices `(a,b),(a+1,b),(a+1,b+1)`; the white triangle has vertices
`(a,b),(a,b+1),(a+1,b+1)`. These are the two halves of the unit coordinate square used in
`Honeycomb`, and realize the projection in §2 [`sec:tetris`] and the covered regions in §3.1.2 [`sec:fattening`]. -/
def triangleRegion (v : HexVertex) : Set DiagonalPoint :=
  let p := latticePoint v.1
  convexHull ℝ {p, p + (if v.2 then (1, 0) else (0, 1)), p + (1, 1)}

/-- The closed rhombus of a honeycomb lozenge, given by its two constituent triangles, as in
§2 [`sec:tetris`]; §3.1.2 [`sec:fattening`]. On a honeycomb edge these triangles share a full edge. This
uses the ordered edge carrier, including its black/white and orientation conventions. -/
def lozengeRegion (e : HexVertex × HexVertex) : Set DiagonalPoint :=
  triangleRegion e.1 ∪ triangleRegion e.2

/-- The region covered by a lozenge pattern, §3.1.2 [`sec:fattening`]. A pattern uses the honeycomb matching edge carrier; its region is the union of its closed tile regions. -/
def coveredRegion (T : Set (HexVertex × HexVertex)) : Set DiagonalPoint :=
  ⋃ e ∈ T, lozengeRegion e

/-- A planar lozenge pattern is a partial matching on the existing honeycomb carrier,
§3.1.2 [`sec:fattening`]. Every tile is an adjacent triangle pair, and different tiles share no
triangle. No extension to a full-plane tiling is required for the fatness definition. -/
def LozengePattern := {T : Set (HexVertex × HexVertex) //
  (∀ e ∈ T, honeycomb.Adj e.1 e.2) ∧
  ∀ e ∈ T, ∀ f ∈ T, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f}

/-- §3.1.2 [`sec:fattening`], tiling clause (§3.1.2 [`sec:fattening`]), applied to the region covered by the pattern.
The parameters are positive, exactly as in `IsFat`. This file treats the plane; the flat-torus
extension mentioned at §3.1.2 [`sec:fattening`] is not treated here. -/
def IsFatPattern (T : LozengePattern)
    (ε r : {x : ℝ // (0 : ℝ) < x}) : Prop :=
  IsFat (coveredRegion T.1) ε r

/-- A row's positive translation vector, along one of the two edge directions of its
orientation, Lemma 3.3 [`lem:straight-tube`]. Reversing a finite row is represented by starting at its other end. -/
def rowStep (a : Fin 3) (d : Fin 2) : HexCoord :=
  ![![(0, 1), (1, 1)], ![(1, 0), (1, 1)], ![(1, 0), (0, 1)]] a d

/-- Data of a finite straight row, Lemma 3.3 [`lem:straight-tube`]; the proof of Proposition 3.6 [`prop:stack-witness`]. Its tiles are honeycomb
edges, rather than a new lozenge carrier. -/
structure StraightRow where
  start : HexCoord
  orientation : Fin 3
  direction : Fin 2
  length : ℕ
  deriving DecidableEq

/-- The `n`-th honeycomb edge in a straight row, Lemma 3.3 [`lem:straight-tube`]. -/
def StraightRow.tile (J : StraightRow) (n : ℕ) : HexVertex × HexVertex :=
  let p := J.start + n • rowStep J.orientation J.direction
  (blackVertex p, whiteVertex (honeycombNeighborCoord p J.orientation))

/-- All tiles in the row, in their black-to-white edge representation. -/
def StraightRow.tiles (J : StraightRow) : Finset (HexVertex × HexVertex) :=
  (Finset.range J.length).image J.tile

/-- A row has no repeated tiles. -/
theorem StraightRow.tile_injective (J : StraightRow) : Function.Injective J.tile := by
  intro n m h
  have hp := congrArg (fun e : HexVertex × HexVertex => e.1.1) h
  change J.start + n • rowStep J.orientation J.direction =
    J.start + m • rowStep J.orientation J.direction at hp
  have hs := add_left_cancel hp
  have hx := congrArg Prod.fst hs
  have hy := congrArg Prod.snd hs
  rcases J with ⟨p, a, d, l⟩
  fin_cases a <;> fin_cases d <;> simp [rowStep] at hx hy <;> omega

/-- The length of a row is its tile count. -/
@[simp] theorem StraightRow.card_tiles (J : StraightRow) : J.tiles.card = J.length := by
  rw [StraightRow.tiles, Finset.card_image_of_injective _ J.tile_injective, Finset.card_range]

/-- Every tile of the row is a honeycomb edge of its specified orientation. -/
theorem StraightRow.tile_adj (J : StraightRow) (n : ℕ) :
    honeycomb.Adj (J.tile n).1 (J.tile n).2 ∧
      edgeOrientation (J.tile n).1 (J.tile n).2 = J.orientation := by
  exact ⟨(honeycomb_adj_black_iff _ _).mpr ⟨J.orientation, rfl⟩,
    edgeOrientation_blackNeighbor _ _⟩

/-- The cover pieces at Proposition 3.6 [`prop:stack-witness`]: either one tile or a straight row. -/
abbrev StackCoverPiece := (HexVertex × HexVertex) ⊕ StraightRow

/-- Tiles covered by a singleton or row piece, Proposition 3.6 [`prop:stack-witness`]. -/
def pieceTiles : StackCoverPiece → Finset (HexVertex × HexVertex)
  | .inl e => {e}
  | .inr J => J.tiles

/-- The row pieces of length at least `L`. A singleton piece is never retained, whatever `L` is;
this is a Lean convention. The proof of Proposition 3.6 [`prop:stack-witness`] makes no such
selection and treats a singleton as a row of length one. -/
noncomputable def retainedRows {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece)
    (L : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => match pieces i with
    | .inl _ => False
    | .inr J => L ≤ J.length

/-- Tiles not covered by any retained row (see `retainedRows`). Like `retainedRows`, this belongs to
the Lean long-row split `longRowSplit`; the proof of Proposition 3.6 [`prop:stack-witness`] works
with all rows. -/
noncomputable def rowRemainder {ι : Type*} [Fintype ι] (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (L : ℝ) : Finset (HexVertex × HexVertex) :=
  T \ (retainedRows pieces L).biUnion (fun i => pieceTiles (pieces i))

/-- The combinatorial long-row split, the proof of Proposition 3.6 [`prop:stack-witness`]. Pieces are indexed, so repeated pieces
are counted with their original multiplicity. The retained family and remainder are definitions,
so retaining all long rows makes no auxiliary choices. The geometric assumptions of the enclosing
proposition play no role in these two counting bounds. -/
theorem longRowSplit {ι : Type*} [Fintype ι] (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (C₀ m B L : ℝ)
    (hC₀ : 1 ≤ C₀) (_hm : 1 ≤ m) (hB : 0 < B) (hL : 1 ≤ L)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)))
    (hpieces : (Fintype.card ι : ℝ) ≤ C₀ * m)
    (hmult : ∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀)
    (hmass : B * m ≤ T.card) :
    ((rowRemainder T pieces L).card : ℝ) ≤ C₀ * L * m ∧
    C₀ * L * m ≤ (C₀ * L / B) * T.card ∧
    ((retainedRows pieces L).card : ℝ) * L ≤
      ∑ i ∈ retainedRows pieces L, ((pieceTiles (pieces i)).card : ℝ) ∧
    (∑ i ∈ retainedRows pieces L, ((pieceTiles (pieces i)).card : ℝ)) ≤ C₀ * T.card := by
  classical
  let P := fun i => pieceTiles (pieces i)
  let K := retainedRows pieces L
  let D := Finset.univ \ K
  have hPT : ∀ i, P i ⊆ T := by
    intro i e he
    rw [hcover]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
  have hdiscard : ∀ i ∈ D, ((P i).card : ℝ) ≤ L := by
    intro i hi
    have hiK : i ∉ K := (Finset.mem_sdiff.mp hi).2
    cases hp : pieces i with
    | inl e => simpa [P, pieceTiles, hp] using hL
    | inr J =>
      have hnot : ¬ L ≤ (J.length : ℝ) := by
        simpa [K, retainedRows, hp] using hiK
      simpa [P, pieceTiles, hp] using (lt_of_not_ge hnot).le
  have hrem : rowRemainder T pieces L ⊆ D.biUnion P := by
    intro e he
    obtain ⟨heT, heK⟩ := Finset.mem_sdiff.mp he
    rw [hcover] at heT
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heT
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, ?_⟩, hei⟩
    intro hiK
    exact heK (Finset.mem_biUnion.mpr ⟨i, hiK, hei⟩)
  have hrembound : ((rowRemainder T pieces L).card : ℝ) ≤ C₀ * L * m := by
    calc
      ((rowRemainder T pieces L).card : ℝ) ≤ ((D.biUnion P).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hrem
      _ ≤ ∑ i ∈ D, ((P i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := D) (t := P))
      _ ≤ ∑ _i ∈ D, L := Finset.sum_le_sum hdiscard
      _ = (D.card : ℝ) * L := by simp
      _ ≤ (Fintype.card ι : ℝ) * L := by
        gcongr
        exact_mod_cast Finset.card_le_univ D
      _ ≤ (C₀ * m) * L := by gcongr
      _ = C₀ * L * m := by ring
  have htotal : (∑ i, ((P i).card : ℝ)) ≤ C₀ * T.card := by
    have hdouble : (∑ i, (P i).card) =
        ∑ e ∈ T, (Finset.univ.filter fun i => e ∈ P i).card := by
      calc
        (∑ i, (P i).card) = ∑ i, ∑ e ∈ T, if e ∈ P i then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          have hf : T.filter (fun e => e ∈ P i) = P i := by
            ext e
            simp only [Finset.mem_filter]
            exact ⟨And.right, fun h => ⟨hPT i h, h⟩⟩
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
          ∑ e ∈ T, ((Finset.univ.filter fun i => e ∈ P i).card : ℝ) := by exact_mod_cast hdouble
      _ ≤ ∑ _e ∈ T, C₀ := Finset.sum_le_sum hmult
      _ = C₀ * T.card := by simp [mul_comm]
  refine ⟨hrembound, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hB).mpr
    have hmul : C₀ * L * (B * m) ≤ C₀ * L * (T.card : ℝ) := by gcongr
    convert hmul using 1; ring
  · calc
      (K.card : ℝ) * L = ∑ _i ∈ K, L := by simp
      _ ≤ ∑ i ∈ K, ((P i).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hret := Finset.mem_filter.mp (show i ∈ Finset.univ.filter _ from hi)
        cases hp : pieces i with
        | inl e => simp [hp] at hret
        | inr J => simpa [P, pieceTiles, hp] using (by simpa [hp] using hret.2 : L ≤ (J.length : ℝ))
  · exact (Finset.sum_le_univ_sum_of_nonneg (s := K) (fun i => Nat.cast_nonneg (α := ℝ) _)).trans htotal

/-- The other orientation sharing the edge direction transverse to the row, the proof of Lemma 3.3 [`lem:straight-tube`].
It depends only on the row orientation and its chosen edge direction. -/
def rowExceptionalOrientation (a : Fin 3) (d : Fin 2) : Fin 3 :=
  ![![1, 2], ![0, 2], ![0, 1]] a d

/-- The exceptional orientation differs from the orientation of the row. -/
theorem rowExceptionalOrientation_ne (a : Fin 3) (d : Fin 2) :
    rowExceptionalOrientation a d ≠ a := by
  fin_cases a <;> fin_cases d <;> norm_num [rowExceptionalOrientation]

/-- At most six ordered orientation pairs are possible, the proof of Lemma 3.3 [`lem:straight-tube`]. -/
theorem row_orientation_pairs_card :
    (Finset.univ.image (fun p : Fin 3 × Fin 2 =>
      (p.1, rowExceptionalOrientation p.1 p.2))).card ≤ 6 := by
  calc
    _ ≤ (Finset.univ : Finset (Fin 3 × Fin 2)).card := Finset.card_image_le
    _ = 6 := by decide

/-- The centroid of a elementary triangle in the diagonal chart (§2 [`sec:tetris`]).
The two formulas average the three vertices in `triangleRegion`. -/
noncomputable def triangleCenter (v : HexVertex) : DiagonalPoint :=
  latticePoint v.1 + if v.2 then (2 / 3, 1 / 3) else (1 / 3, 2 / 3)

/-- The center of a lozenge is the midpoint of its two triangle centroids, Lemma 3.3 [`lem:straight-tube`].
Its carrier remains the existing ordered honeycomb edge. -/
noncomputable def lozengeCenter (e : HexVertex × HexVertex) : DiagonalPoint :=
  (1 / 2 : ℝ) • (triangleCenter e.1 + triangleCenter e.2)

/-- The neighborhood before taking tiling closure, Lemma 3.3 [`lem:straight-tube`]: a union of open balls,
one centered at each tile of the given row. -/
noncomputable def rowBallUnion (J : StraightRow) (R : ℝ) : Set DiagonalPoint :=
  triangularBallUnion (lozengeCenter '' (J.tiles : Set (HexVertex × HexVertex))) R

/-- Tiling closure includes precisely the tiles meeting a region in positive area, Lemma 3.3 [`lem:straight-tube`]. The tiling is a set of edges on the honeycomb carrier. -/
noncomputable def tilingClosure (φ : Set (HexVertex × HexVertex)) (A : Set DiagonalPoint) :
    Set (HexVertex × HexVertex) :=
  {e ∈ φ | 0 < diagonalArea (lozengeRegion e ∩ A)}

/-- The straight-row tube `U_R(J)`, Lemma 3.3 [`lem:straight-tube`]. -/
noncomputable def straightTube (φ : Set (HexVertex × HexVertex)) (J : StraightRow) (R : ℝ) :
    Set (HexVertex × HexVertex) :=
  tilingClosure φ (rowBallUnion J R)

/-- The symmetric tile incidence relation of a full-plane honeycomb matching. Reversing an
ordered tile does not change its geometric region (the proof of Lemma 3.3 [`lem:straight-tube`]). -/
def Matched (φ : Set (HexVertex × HexVertex)) (v w : HexVertex) : Prop :=
  (v, w) ∈ φ ∨ (w, v) ∈ φ

private theorem matched_symm {φ : Set (HexVertex × HexVertex)} {v w : HexVertex}
    (h : Matched φ v w) : Matched φ w v := h.symm

private theorem matched_adj {φ : Set (HexVertex × HexVertex)}
    (hφ : IsPerfectHoneycombMatching φ) {v w : HexVertex} (h : Matched φ v w) :
    honeycomb.Adj v w := by
  rcases h with h | h
  · exact hφ.1 _ h
  · exact (hφ.1 _ h).symm

private theorem matched_existsUnique {φ : Set (HexVertex × HexVertex)}
    (hφ : IsPerfectHoneycombMatching φ) (v : HexVertex) : ∃! w, Matched φ v w := by
  obtain ⟨⟨x, y⟩, ⟨he, hv⟩, hu⟩ := hφ.2 v
  rcases hv with hv | hv
  · subst v
    refine ⟨y, Or.inl he, ?_⟩
    intro w hw
    rcases hw with hw | hw
    · have h := hu (x, w) ⟨hw, Or.inl rfl⟩
      exact congrArg (fun e => e.2) h
    · have h := hu (w, x) ⟨hw, Or.inr rfl⟩
      have hxx : x = y := congrArg (fun e => e.2) h
      exact False.elim (hφ.1 _ he |>.ne hxx)
  · subst v
    refine ⟨x, Or.inr he, ?_⟩
    intro w hw
    rcases hw with hw | hw
    · have h := hu (y, w) ⟨hw, Or.inl rfl⟩
      have hxy : y = x := congrArg (fun e => e.1) h
      exact False.elim (hφ.1 _ he |>.ne hxy.symm)
    · have h := hu (w, y) ⟨hw, Or.inr rfl⟩
      exact congrArg (fun e => e.1) h

theorem matched_bw_existsUnique {φ : Set (HexVertex × HexVertex)}
    (hφ : IsPerfectHoneycombMatching φ) (p : HexCoord) :
    ∃! q, Matched φ (blackVertex p) (whiteVertex q) := by
  obtain ⟨w, hw, hu⟩ := matched_existsUnique hφ (blackVertex p)
  obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p w).mp (matched_adj hφ hw)
  refine ⟨honeycombNeighborCoord p i, hw, ?_⟩
  intro q hq
  exact congrArg (fun v : HexVertex => v.1) (hu _ hq)

theorem matched_wb_existsUnique {φ : Set (HexVertex × HexVertex)}
    (hφ : IsPerfectHoneycombMatching φ) (q : HexCoord) :
    ∃! p, Matched φ (blackVertex p) (whiteVertex q) := by
  obtain ⟨v, hv, hu⟩ := matched_existsUnique hφ (whiteVertex q)
  obtain ⟨i, rfl⟩ := (honeycomb_adj_white_iff q v).mp (matched_adj hφ hv)
  refine ⟨honeycombWhiteNeighborCoord q i, matched_symm hv, ?_⟩
  intro p hp
  exact congrArg (fun v : HexVertex => v.1) (hu _ (matched_symm hp))

/-- A full-plane tiling pairs black and white triangles bijectively. This is the existing
perfect honeycomb matching carrier, with no additional geometric assumptions. -/
noncomputable def matchingEquiv (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) : HexCoord ≃ HexCoord where
  toFun p := (matched_bw_existsUnique hφ p).choose
  invFun q := (matched_wb_existsUnique hφ q).choose
  left_inv p := ((matched_wb_existsUnique hφ _).choose_spec.2 p
    (matched_bw_existsUnique hφ p).choose_spec.1).symm
  right_inv q := ((matched_bw_existsUnique hφ _).choose_spec.2 q
    (matched_wb_existsUnique hφ q).choose_spec.1).symm

/-- The equivalence records exactly the tiles of the tiling, allowing either endpoint order. -/
theorem matchingEquiv_eq_iff (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (p q : HexCoord) :
    matchingEquiv φ hφ p = q ↔ Matched φ (blackVertex p) (whiteVertex q) := by
  constructor
  · intro h
    rw [← h]
    exact (matched_bw_existsUnique hφ p).choose_spec.1
  · intro h
    exact ((matched_bw_existsUnique hφ p).choose_spec.2 q h).symm

/-- The third orientation is absent from the midpoint paths (the proof of Lemma 3.3 [`lem:straight-tube`]). -/
def rowThirdOrientation (a : Fin 3) (d : Fin 2) : Fin 3 :=
  ![![2, 1], ![2, 0], ![1, 0]] a d

/-- Actual shared-edge midpoint in the diagonal plane. For an edge of excluded orientation
`k`, the common triangle side has midpoint `p+(1/2,0)`, `p+(1,1/2)`, or `p+(1/2,1/2)`
for `k=0,1,2`. These follow from the vertices in `triangleRegion`; hence indexing a path
vertex by `p` differs from its geometric position only by this fixed translation.
See §2 [`sec:tetris`]; the proof of Lemma 3.3 [`lem:straight-tube`]. -/
noncomputable def commonDirectionMidpoint (a : Fin 3) (d : Fin 2) (p : HexCoord) :
    DiagonalPoint :=
  latticePoint p + (![((1 / 2 : ℝ), 0), (1, (1 / 2 : ℝ)),
    ((1 / 2 : ℝ), (1 / 2 : ℝ))] (rowThirdOrientation a d))

/-- Integer coordinates of the honeycomb white neighbor offset. -/
def orientationOffset (i : Fin 3) : HexCoord := honeycombNeighborCoord (0, 0) i

private theorem neighbor_eq_add (p : HexCoord) (i : Fin 3) :
    honeycombNeighborCoord p i = p + orientationOffset i := by
  fin_cases i <;> simp [orientationOffset, honeycombNeighborCoord, sub_eq_add_neg]

/-- The orientation of the time direction on midpoint paths, the proof of Lemma 3.3 [`lem:straight-tube`]. -/
def rowForward (a : Fin 3) (d : Fin 2) : Bool := ![![true, true], ![false, false],
  ![true, false]] a d

/-- The affine time coordinate on common-direction edge midpoints (the proof of Lemma 3.3 [`lem:straight-tube`]).
Midpoints are indexed by their incident black triangle; the omitted midpoint offset is constant. -/
def rowTime (a : Fin 3) (d : Fin 2) (p : HexCoord) : ℤ :=
  ![![p.2 - p.1, p.1], ![p.1 - p.2, p.2], ![p.1, p.2]] a d

/-- The sheared coordinate `q=(v-u)/2` on the same midpoint lattice (the proof of Lemma 3.3 [`lem:straight-tube`]).
An `a` step preserves this coordinate and a `b` step decreases it by one. -/
def rowLevel (a : Fin 3) (d : Fin 2) (p : HexCoord) : ℤ :=
  ![![p.1, p.2 - p.1], ![p.2, p.1 - p.2], ![-p.2, -p.1]] a d

/-- The two integer coordinates determine a common-direction midpoint uniquely. -/
theorem rowCoordinates_injective (a : Fin 3) (d : Fin 2) :
    Function.Injective (fun p => (rowTime a d p, rowLevel a d p)) := by
  intro p q h
  have hu := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  apply Prod.ext
  all_goals fin_cases a <;> fin_cases d <;> simp [rowTime, rowLevel] at hu hq ⊢ <;> omega

/-- A common-direction edge is indexed by the black triangle on one side and the white triangle
of the third orientation on the other side. Its midpoint is inactive exactly when these two
triangles form a third-orientation tile. The remaining midpoints carry the paths of the proof of Lemma 3.3 [`lem:straight-tube`]. -/
def ActiveMidpoint (φ : Set (HexVertex × HexVertex)) (a : Fin 3) (d : Fin 2)
    (p : HexCoord) : Prop :=
  ¬ Matched φ (blackVertex p) (whiteVertex (honeycombNeighborCoord p
    (rowThirdOrientation a d)))

/-- Alternating a third-orientation lattice edge with a matching edge gives the next midpoint.
The inverse gives the opposite continuation. Fixed points are precisely the inactive midpoints.
See the proof of Lemma 3.3 [`lem:straight-tube`]. -/
noncomputable def midpointPermutation (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) : Equiv.Perm HexCoord :=
  let f : Equiv.Perm HexCoord :=
    (Equiv.addRight (orientationOffset (rowThirdOrientation a d))).trans
      (matchingEquiv φ hφ).symm
  if rowForward a d then f else f.symm

/-- Signed midpoint displacement across a tile of orientation `i`, the proof of Lemma 3.3 [`lem:straight-tube`]. -/
def midpointStep (a : Fin 3) (d : Fin 2) (i : Fin 3) : HexCoord :=
  if rowForward a d then orientationOffset (rowThirdOrientation a d) - orientationOffset i
  else orientationOffset i - orientationOffset (rowThirdOrientation a d)

private theorem midpointStep_row (a : Fin 3) (d : Fin 2) :
    midpointStep a d a = rowStep a d := by
  fin_cases a <;> fin_cases d <;>
    norm_num [midpointStep, rowForward, rowThirdOrientation, orientationOffset,
      honeycombNeighborCoord, rowStep]

/-- In the source sheared coordinates the row step preserves level and the exceptional step
decreases it by one; both advance time by one (the proof of Lemma 3.3 [`lem:straight-tube`]). -/
theorem midpointStep_coordinates (a : Fin 3) (d : Fin 2) (p : HexCoord) :
    (rowTime a d (p + midpointStep a d a) = rowTime a d p + 1 ∧
      rowLevel a d (p + midpointStep a d a) = rowLevel a d p) ∧
    (rowTime a d (p + midpointStep a d (rowExceptionalOrientation a d)) =
        rowTime a d p + 1 ∧
      rowLevel a d (p + midpointStep a d (rowExceptionalOrientation a d)) =
        rowLevel a d p - 1) := by
  fin_cases a <;> fin_cases d <;>
    simp [midpointStep, rowForward, rowThirdOrientation, orientationOffset,
      honeycombNeighborCoord, rowExceptionalOrientation, rowTime, rowLevel] <;> omega

private theorem matchingEquiv_neighbor (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (p : HexCoord) :
    ∃ i, matchingEquiv φ hφ p = p + orientationOffset i := by
  have hm := (matchingEquiv_eq_iff φ hφ p _).mp rfl
  obtain ⟨i, hi⟩ := (honeycomb_adj_black_iff p _).mp (matched_adj hφ hm)
  exact ⟨i, (congrArg (fun v : HexVertex => v.1) hi).trans (neighbor_eq_add p i)⟩

private theorem matchingEquiv_symm_neighbor (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (q : HexCoord) :
    ∃ i, (matchingEquiv φ hφ).symm q = q - orientationOffset i := by
  obtain ⟨i, hi⟩ := matchingEquiv_neighbor φ hφ ((matchingEquiv φ hφ).symm q)
  rw [Equiv.apply_symm_apply] at hi
  exact ⟨i, eq_sub_iff_add_eq.mpr hi.symm⟩

/-- In `(u,v)`, with `v=u+2q`, the two directed steps are precisely `(1,1)` and `(1,-1)`
as in the proof of Lemma 3.3 [`lem:straight-tube`]. Translating midpoint positions by their common fixed offset does not
change these displacement coordinates. -/
theorem midpointStep_uv (a : Fin 3) (d : Fin 2) (p : HexCoord) :
    (rowTime a d (p + midpointStep a d a) - rowTime a d p,
      (rowTime a d (p + midpointStep a d a) + 2 * rowLevel a d (p + midpointStep a d a)) -
        (rowTime a d p + 2 * rowLevel a d p)) = (1, 1) ∧
    (rowTime a d (p + midpointStep a d (rowExceptionalOrientation a d)) - rowTime a d p,
      (rowTime a d (p + midpointStep a d (rowExceptionalOrientation a d)) +
        2 * rowLevel a d (p + midpointStep a d (rowExceptionalOrientation a d))) -
          (rowTime a d p + 2 * rowLevel a d p)) = (1, -1) := by
  obtain ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩ := midpointStep_coordinates a d p
  rw [ha₁, ha₂, hb₁, hb₂]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

/-- Every midpoint either lies inside a third-orientation tile and is fixed, or it has one
of the two allowed forward steps. This derives the path steps directly from the matching. -/
theorem midpointPermutation_steps (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord) :
    midpointPermutation φ hφ a d p = p ∨
    midpointPermutation φ hφ a d p = p + midpointStep a d a ∨
    midpointPermutation φ hφ a d p =
      p + midpointStep a d (rowExceptionalOrientation a d) := by
  by_cases hf : rowForward a d = true
  · obtain ⟨i, hi⟩ := matchingEquiv_symm_neighbor φ hφ
      (p + orientationOffset (rowThirdOrientation a d))
    have heq : midpointPermutation φ hφ a d p = p + midpointStep a d i := by
      simpa [midpointPermutation, midpointStep, hf, Equiv.trans_apply, sub_eq_add_neg,
        add_assoc] using hi
    have hcases : i = rowThirdOrientation a d ∨ i = a ∨
        i = rowExceptionalOrientation a d := by
      fin_cases a <;> fin_cases d <;> fin_cases i <;>
        norm_num [rowThirdOrientation, rowExceptionalOrientation]
    rcases hcases with rfl | rfl | rfl
    · left
      simpa [midpointStep, hf] using heq
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  · have hf' : rowForward a d = false := Bool.eq_false_iff.mpr hf
    obtain ⟨i, hi⟩ := matchingEquiv_neighbor φ hφ p
    have heq : midpointPermutation φ hφ a d p = p + midpointStep a d i := by
      simp [midpointPermutation, midpointStep, hf', Equiv.trans_apply, hi,
        sub_eq_add_neg, add_assoc]
    have hcases : i = rowThirdOrientation a d ∨ i = a ∨
        i = rowExceptionalOrientation a d := by
      fin_cases a <;> fin_cases d <;> fin_cases i <;>
        norm_num [rowThirdOrientation, rowExceptionalOrientation]
    rcases hcases with rfl | rfl | rfl
    · left
      simpa [midpointStep, hf'] using heq
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)

/-- Active midpoint paths advance by one in time and have level decrement zero or one. -/
theorem midpointPermutation_coordinates (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : midpointPermutation φ hφ a d p ≠ p) :
    rowTime a d (midpointPermutation φ hφ a d p) = rowTime a d p + 1 ∧
      (rowLevel a d (midpointPermutation φ hφ a d p) = rowLevel a d p ∨
       rowLevel a d (midpointPermutation φ hφ a d p) = rowLevel a d p - 1) := by
  rcases midpointPermutation_steps φ hφ a d p with h | h | h
  · exact (hp h).elim
  · rw [h]
    exact ⟨(midpointStep_coordinates a d p).1.1,
      Or.inl (midpointStep_coordinates a d p).1.2⟩
  · rw [h]
    exact ⟨(midpointStep_coordinates a d p).2.1,
      Or.inr (midpointStep_coordinates a d p).2.2⟩

/-- The inactive midpoints are exactly the fixed points of continuation. -/
theorem midpointPermutation_ne_iff (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord) :
    midpointPermutation φ hφ a d p ≠ p ↔ ActiveMidpoint φ a d p := by
  change (midpointPermutation φ hφ a d p ≠ p) ↔
    ¬ Matched φ (blackVertex p) (whiteVertex (honeycombNeighborCoord p _))
  rw [← matchingEquiv_eq_iff φ hφ, neighbor_eq_add]
  apply not_congr
  by_cases hf : rowForward a d = true
  · simp only [midpointPermutation, hf, ↓reduceIte, Equiv.trans_apply]
    change (matchingEquiv φ hφ).symm
        (p + orientationOffset (rowThirdOrientation a d)) = p ↔ _
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  · have hf' : rowForward a d = false := Bool.eq_false_iff.mpr hf
    simp only [midpointPermutation, hf', ↓reduceIte, Equiv.symm_trans_apply,
      Equiv.symm_symm]
    change matchingEquiv φ hφ p - orientationOffset (rowThirdOrientation a d) = p ↔ _
    exact sub_eq_iff_eq_add

/-- The bi-infinite midpoint path through `p`, the proof of Lemma 3.3 [`lem:straight-tube`]. Its vertices are powers of
the continuation permutation; using integer powers includes both time directions. -/
noncomputable def midpointPath (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (n : ℤ) : HexCoord := (midpointPermutation φ hφ a d ^ n) p

@[simp] theorem midpointPath_zero (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord) :
    midpointPath φ hφ a d p 0 = p := by simp [midpointPath]

/-- Every integer-indexed path vertex has the unique prescribed successor. -/
theorem midpointPath_succ (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord) (n : ℤ) :
    midpointPath φ hφ a d p (n + 1) =
      midpointPermutation φ hφ a d (midpointPath φ hφ a d p n) := by
  simp only [midpointPath, show n + 1 = 1 + n by omega, zpow_add, zpow_one,
    Equiv.Perm.mul_apply]

/-- A path through an active midpoint is active for all integer times, and its time coordinate
is exactly the integer parameter plus its initial time. In particular no such path has an end
or a repeated vertex. -/
theorem midpointPath_time (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : ActiveMidpoint φ a d p) (n : ℤ) :
    ActiveMidpoint φ a d (midpointPath φ hφ a d p n) ∧
      rowTime a d (midpointPath φ hφ a d p n) = rowTime a d p + n := by
  let f := midpointPermutation φ hφ a d
  have hactive : ∀ x, f x ≠ x ↔ ActiveMidpoint φ a d x :=
    midpointPermutation_ne_iff φ hφ a d
  induction n using Int.induction_on with
  | zero => simpa using hp
  | succ n ih =>
    rw [midpointPath_succ]
    have hn : f (midpointPath φ hφ a d p n) ≠ midpointPath φ hφ a d p n :=
      (hactive _).mpr ih.1
    have hnext : f (f (midpointPath φ hφ a d p n)) ≠ f (midpointPath φ hφ a d p n) :=
      fun h => hn (f.injective h)
    refine ⟨(hactive _).mp hnext, ?_⟩
    have ht := (midpointPermutation_coordinates φ hφ a d _ hn).1
    rw [ih.2] at ht
    exact ht.trans (by omega)
  | pred n ih =>
    have hstep : f (midpointPath φ hφ a d p (-(n : ℤ) - 1)) =
        midpointPath φ hφ a d p (-(n : ℤ)) := by
      rw [← midpointPath_succ]
      congr 1
      omega
    have hprev : f (midpointPath φ hφ a d p (-(n : ℤ) - 1)) ≠
        midpointPath φ hφ a d p (-(n : ℤ) - 1) := by
      intro heq
      have : f (midpointPath φ hφ a d p (-(n : ℤ))) =
          midpointPath φ hφ a d p (-(n : ℤ)) := by
        rw [← hstep, heq]
        exact heq
      exact ((hactive _).mpr ih.1) this
    refine ⟨(hactive _).mp hprev, ?_⟩
    have ht := (midpointPermutation_coordinates φ hφ a d _ hprev).1
    rw [hstep, ih.2] at ht
    omega

/-- Integer times on an active path give distinct midpoints. -/
theorem midpointPath_injective (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : ActiveMidpoint φ a d p) : Function.Injective (midpointPath φ hφ a d p) := by
  intro m n h
  have ht := congrArg (rowTime a d) h
  rw [(midpointPath_time φ hφ a d p hp m).2,
    (midpointPath_time φ hφ a d p hp n).2] at ht
  omega

/-- The incoming common-direction midpoint of a tile, indexed by a black triangle and an
orientation (the proof of Lemma 3.3 [`lem:straight-tube`]). The corresponding outgoing index is obtained by `midpointStep`.
These indices refer to the two actual parallel boundary edges of the lozenge. -/
def tileIncoming (a : Fin 3) (d : Fin 2) (p : HexCoord) (i : Fin 3) : HexCoord :=
  if rowForward a d then p - midpointStep a d i else p

/-- A matching tile continues from its incoming midpoint to its outgoing midpoint. -/
theorem midpointPermutation_tile (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (i : Fin 3) (he : Matched φ (blackVertex p) (whiteVertex (honeycombNeighborCoord p i))) :
    midpointPermutation φ hφ a d (tileIncoming a d p i) =
      tileIncoming a d p i + midpointStep a d i := by
  have hmate : matchingEquiv φ hφ p = p + orientationOffset i := by
    rw [← neighbor_eq_add]
    exact (matchingEquiv_eq_iff φ hφ p _).mpr he
  by_cases hf : rowForward a d = true
  · simp only [midpointPermutation, tileIncoming, midpointStep, hf, ↓reduceIte,
      Equiv.trans_apply]
    change (matchingEquiv φ hφ).symm
        (p - (orientationOffset (rowThirdOrientation a d) - orientationOffset i) +
          orientationOffset (rowThirdOrientation a d)) =
      p - (orientationOffset (rowThirdOrientation a d) - orientationOffset i) +
        (orientationOffset (rowThirdOrientation a d) - orientationOffset i)
    have harg : p - (orientationOffset (rowThirdOrientation a d) - orientationOffset i) +
        orientationOffset (rowThirdOrientation a d) = matchingEquiv φ hφ p := by
      rw [hmate]
      abel
    rw [harg, Equiv.symm_apply_apply]
    abel
  · have hf' : rowForward a d = false := Bool.eq_false_iff.mpr hf
    simp only [midpointPermutation, tileIncoming, midpointStep, hf', ↓reduceIte,
      Equiv.symm_trans_apply, Equiv.symm_symm]
    change matchingEquiv φ hφ p - orientationOffset (rowThirdOrientation a d) =
      p + (orientationOffset i - orientationOffset (rowThirdOrientation a d))
    rw [hmate]
    abel

/-- Initial incoming midpoint of the row, the proof of Lemma 3.3 [`lem:straight-tube`]. -/
def StraightRow.pathStart (J : StraightRow) : HexCoord :=
  tileIncoming J.orientation J.direction J.start J.orientation

/-- The incoming indices of row tiles form the same translated arithmetic progression. -/
theorem row_tileIncoming (J : StraightRow) (n : ℕ) :
    tileIncoming J.orientation J.direction (J.start + n • rowStep J.orientation J.direction)
      J.orientation = J.pathStart + n • rowStep J.orientation J.direction := by
  simp only [StraightRow.pathStart, tileIncoming, midpointStep_row]
  split <;> abel

/-- Consecutive row lozenges give consecutive continuation steps, without any premise about
paths added to the tiling hypothesis. -/
theorem StraightRow.midpoint_step (J : StraightRow) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hJ : (J.tiles : Set _) ⊆ φ)
    (n : ℕ) (hn : n < J.length) :
    midpointPermutation φ hφ J.orientation J.direction
        (J.pathStart + n • rowStep J.orientation J.direction) =
      J.pathStart + (n + 1) • rowStep J.orientation J.direction := by
  have hmem : J.tile n ∈ φ := hJ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
  have htile := midpointPermutation_tile φ hφ J.orientation J.direction
    (J.start + n • rowStep J.orientation J.direction) J.orientation (Or.inl hmem)
  rw [row_tileIncoming, midpointStep_row] at htile
  simpa only [add_nsmul, one_nsmul, add_assoc] using htile

/-- A whole row is one consecutive segment of an integer-indexed midpoint orbit. -/
theorem StraightRow.midpointPath_eq (J : StraightRow) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hJ : (J.tiles : Set _) ⊆ φ)
    (n : ℕ) (hn : n ≤ J.length) :
    midpointPath φ hφ J.orientation J.direction J.pathStart (n : ℤ) =
      J.pathStart + n • rowStep J.orientation J.direction := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, midpointPath_succ, ih (by omega)]
    exact J.midpoint_step φ hφ hJ n (by omega)

/-- Two active paths at the same time strictly preserve their order in the sheared coordinate.
Unique continuation rules out equality at the next time. -/
theorem midpointPermutation_order (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2)
    {p q : HexCoord} (hp : ActiveMidpoint φ a d p) (hq : ActiveMidpoint φ a d q)
    (ht : rowTime a d p = rowTime a d q) (hlevel : rowLevel a d p < rowLevel a d q) :
    rowLevel a d (midpointPermutation φ hφ a d p) <
      rowLevel a d (midpointPermutation φ hφ a d q) := by
  have hpc := midpointPermutation_coordinates φ hφ a d p
    ((midpointPermutation_ne_iff φ hφ a d p).mpr hp)
  have hqc := midpointPermutation_coordinates φ hφ a d q
    ((midpointPermutation_ne_iff φ hφ a d q).mpr hq)
  have hne : rowLevel a d (midpointPermutation φ hφ a d p) ≠
      rowLevel a d (midpointPermutation φ hφ a d q) := by
    intro heq
    have hcoord : (rowTime a d (midpointPermutation φ hφ a d p),
        rowLevel a d (midpointPermutation φ hφ a d p)) =
        (rowTime a d (midpointPermutation φ hφ a d q),
          rowLevel a d (midpointPermutation φ hφ a d q)) := by
      exact Prod.ext (by omega) heq
    have h := (midpointPermutation φ hφ a d).injective
      (rowCoordinates_injective a d hcoord)
    subst q
    omega
  omega

/-- Straight line interpolation between path vertices preserves strict order, so path edges
cannot cross. These are the sheared affine coordinates of the proof of Lemma 3.3 [`lem:straight-tube`]. -/
theorem midpointPaths_noncrossing (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2)
    {p q : HexCoord} (hp : ActiveMidpoint φ a d p) (hq : ActiveMidpoint φ a d q)
    (ht : rowTime a d p = rowTime a d q) (hlevel : rowLevel a d p < rowLevel a d q)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * (rowLevel a d p : ℝ) +
        s * (rowLevel a d (midpointPermutation φ hφ a d p) : ℝ) <
      (1 - s) * (rowLevel a d q : ℝ) +
        s * (rowLevel a d (midpointPermutation φ hφ a d q) : ℝ) := by
  have hnext : (rowLevel a d (midpointPermutation φ hφ a d p) : ℝ) <
      (rowLevel a d (midpointPermutation φ hφ a d q) : ℝ) := by
    exact_mod_cast midpointPermutation_order φ hφ a d hp hq ht hlevel
  have hlevel' : (rowLevel a d p : ℝ) < (rowLevel a d q : ℝ) := by exact_mod_cast hlevel
  rcases hs with ⟨hs0, hs1⟩
  by_cases hsone : s = 1
  · simpa [hsone] using hnext
  · have hslt : s < 1 := lt_of_le_of_ne hs1 hsone
    have hleft := mul_lt_mul_of_pos_left hlevel' (by linarith : 0 < 1 - s)
    have hright := mul_le_mul_of_nonneg_left hnext.le hs0
    linarith

/-- Levels are nonincreasing on every active bi-infinite path. -/
theorem midpointPath_level_antitone (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : ActiveMidpoint φ a d p) :
    Antitone (fun n : ℤ => rowLevel a d (midpointPath φ hφ a d p n)) := by
  apply antitone_int_of_succ_le
  intro n
  rw [midpointPath_succ]
  have hn := (midpointPath_time φ hφ a d p hp n).1
  have hc := (midpointPermutation_coordinates φ hφ a d _
    ((midpointPermutation_ne_iff φ hφ a d _).mpr hn)).2
  omega

/-- Starting at a different vertex of an orbit translates its integer parameter. -/
theorem midpointPath_shift (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (m n : ℤ) :
    midpointPath φ hφ a d (midpointPath φ hφ a d p m) n =
      midpointPath φ hφ a d p (n + m) := by
  simp only [midpointPath, zpow_add, Equiv.Perm.mul_apply]

/-- Two paths sharing a midpoint coincide after a shift of their integer parameters.
Together with `midpointPaths_noncrossing`, this rules out both shared vertices and crossings
between distinct paths. -/
theorem midpointPath_meet (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p q : HexCoord)
    (m n : ℤ) (h : midpointPath φ hφ a d p m = midpointPath φ hφ a d q n)
    (k : ℤ) :
    midpointPath φ hφ a d p (k + m) = midpointPath φ hφ a d q (k + n) := by
  rw [← midpointPath_shift, ← midpointPath_shift, h]

/-- A row's successive midpoints have time increment one and constant sheared level. -/
theorem StraightRow.midpoint_coordinates (J : StraightRow) (n : ℕ) :
    rowTime J.orientation J.direction (J.pathStart + n • rowStep J.orientation J.direction) =
        rowTime J.orientation J.direction J.pathStart + n ∧
      rowLevel J.orientation J.direction (J.pathStart + n • rowStep J.orientation J.direction) =
        rowLevel J.orientation J.direction J.pathStart := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := (midpointStep_coordinates J.orientation J.direction
      (J.pathStart + n • rowStep J.orientation J.direction)).1
    rw [midpointStep_row] at hc
    simpa only [add_nsmul, one_nsmul, add_assoc, Nat.cast_add, Nat.cast_one] using
      And.intro (hc.1.trans (by rw [ih.1]; omega)) (hc.2.trans ih.2)

/-- Every step within the row is active and has orientation `a`. The zero-length case is
vacuous; no nonemptiness premise is added to the source row hypothesis. -/
theorem StraightRow.midpoint_active (J : StraightRow) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hJ : (J.tiles : Set _) ⊆ φ)
    (n : ℕ) (hn : n < J.length) :
    ActiveMidpoint φ J.orientation J.direction
      (J.pathStart + n • rowStep J.orientation J.direction) := by
  apply (midpointPermutation_ne_iff φ hφ J.orientation J.direction _).mp
  intro h
  rw [J.midpoint_step φ hφ hJ n hn] at h
  have ht := congrArg (rowTime J.orientation J.direction) h
  rw [(J.midpoint_coordinates (n + 1)).1, (J.midpoint_coordinates n).1] at ht
  omega

/-- `lem:straight-tube#path-structure`, the proof of Lemma 3.3 [`lem:straight-tube`]. The paths are the active orbits of
`midpointPermutation`: every midpoint has a unique successor and predecessor because it is a
permutation. Integer-indexed active orbits are injective; their linearly interpolated edges
preserve strict transverse order, so distinct paths do not cross. Third-orientation tiles
correspond exactly to inactive fixed points. The given row is one consecutive orbit segment. -/
theorem straightTube_pathStructure (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ φ) :
    (∀ p, midpointPermutation φ hφ J.orientation J.direction p ≠ p ↔
      ActiveMidpoint φ J.orientation J.direction p) ∧
    (∀ p, ActiveMidpoint φ J.orientation J.direction p →
      Function.Injective (midpointPath φ hφ J.orientation J.direction p) ∧
      (∀ n, ActiveMidpoint φ J.orientation J.direction
          (midpointPath φ hφ J.orientation J.direction p n) ∧
        rowTime J.orientation J.direction
          (midpointPath φ hφ J.orientation J.direction p n) =
            rowTime J.orientation J.direction p + n) ∧
      Antitone (fun n => rowLevel J.orientation J.direction
        (midpointPath φ hφ J.orientation J.direction p n))) ∧
    (∀ p q, ActiveMidpoint φ J.orientation J.direction p →
      ActiveMidpoint φ J.orientation J.direction q →
      rowTime J.orientation J.direction p = rowTime J.orientation J.direction q →
      rowLevel J.orientation J.direction p < rowLevel J.orientation J.direction q →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) * (rowLevel J.orientation J.direction p : ℝ) +
            s * (rowLevel J.orientation J.direction
              (midpointPermutation φ hφ J.orientation J.direction p) : ℝ) <
          (1 - s) * (rowLevel J.orientation J.direction q : ℝ) +
            s * (rowLevel J.orientation J.direction
              (midpointPermutation φ hφ J.orientation J.direction q) : ℝ)) ∧
    (∀ n : ℕ, n ≤ J.length →
      midpointPath φ hφ J.orientation J.direction J.pathStart (n : ℤ) =
        J.pathStart + n • rowStep J.orientation J.direction) ∧
    (∀ n : ℕ, n < J.length →
      ActiveMidpoint φ J.orientation J.direction
        (J.pathStart + n • rowStep J.orientation J.direction) ∧
      midpointPermutation φ hφ J.orientation J.direction
          (J.pathStart + n • rowStep J.orientation J.direction) =
        J.pathStart + (n + 1) • rowStep J.orientation J.direction) ∧
    rowExceptionalOrientation J.orientation J.direction ≠ J.orientation := by
  refine ⟨midpointPermutation_ne_iff φ hφ J.orientation J.direction, ?_,
    (fun _ _ hp hq ht hl s hs =>
      midpointPaths_noncrossing φ hφ J.orientation J.direction hp hq ht hl s hs),
    J.midpointPath_eq φ hφ hJ, ?_,
    rowExceptionalOrientation_ne J.orientation J.direction⟩
  · intro p hp
    exact ⟨midpointPath_injective φ hφ J.orientation J.direction p hp,
      midpointPath_time φ hφ J.orientation J.direction p hp,
      midpointPath_level_antitone φ hφ J.orientation J.direction p hp⟩
  · intro n hn
    exact ⟨J.midpoint_active φ hφ hJ n hn, J.midpoint_step φ hφ hJ n hn⟩

/-!
## Statements

### §3.1.2 [`sec:fattening`]: planar clause, §3.1.2 [`sec:fattening`]

```lean
def IsFat (W : Set DiagonalPoint) (ε r : {x : ℝ // (0 : ℝ) < x}) : Prop :=
  ∃ Wf Wboundary : Set DiagonalPoint,
    W = Wf ∪ Wboundary ∧
      (∃ centers : Set DiagonalPoint, Wf = triangularBallUnion centers r.1) ∧
      diagonalArea Wboundary ≤ ENNReal.ofReal ε.1 * diagonalArea W
```

- Planar set: `W : Set DiagonalPoint`; the chart and area are derived from Υ above.
- Positive parameters: the subtype of `ε r` imposes exactly `0 < ε` and `0 < r`.
- Decomposition: `∃ Wf Wboundary` and `W = Wf ∪ Wboundary`.
- Fat part: `∃ centers`, with `Wf = triangularBallUnion centers r.1`.
- Exceptional area: `diagonalArea Wboundary ≤ ofReal ε.1 * diagonalArea W`.

### §3.1.2 [`sec:fattening`]: pattern clause, §3.1.2 [`sec:fattening`]

```lean
def IsFatPattern (T : LozengePattern)
    (ε r : {x : ℝ // (0 : ℝ) < x}) : Prop :=
  IsFat (coveredRegion T.1) ε r
```

- Pattern: `T : LozengePattern` is a partial matching on the edge carrier.
- Covered region: `coveredRegion` is the union of the two closed elementary triangles of each tile.
- Positive parameters and the fatness condition: inherited verbatim through `IsFat`.
- The torus clause is omitted.

### `prop:stack-witness#long-row-split`, the proof of Proposition 3.6 [`prop:stack-witness`]

```lean
theorem longRowSplit {ι : Type*} [Fintype ι] (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (C₀ m B L : ℝ)
    (hC₀ : 1 ≤ C₀) (_hm : 1 ≤ m) (hB : 0 < B) (hL : 1 ≤ L)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)))
    (hpieces : (Fintype.card ι : ℝ) ≤ C₀ * m)
    (hmult : ∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀)
    (hmass : B * m ≤ T.card) :
    ((rowRemainder T pieces L).card : ℝ) ≤ C₀ * L * m ∧
    C₀ * L * m ≤ (C₀ * L / B) * T.card ∧
    ((retainedRows pieces L).card : ℝ) * L ≤
      ∑ i ∈ retainedRows pieces L, ((pieceTiles (pieces i)).card : ℝ) ∧
    (∑ i ∈ retainedRows pieces L, ((pieceTiles (pieces i)).card : ℝ)) ≤ C₀ * T.card
```

- Given finite cover: `ι`, `[Fintype ι]`, and `pieces`; `hcover` says their union is `T`.
- Pieces are singleton tiles or straight rows: the sum carrier `StackCoverPiece`.
- `C₀ ≥ 1` and `m ≥ 1`: `hC₀` and `_hm`.
- Positive `B` and threshold `L ≥ 1`: `hB` and `hL`, inherited from the enclosing proposition's
  scale assumptions; the counting estimate itself holds at these weaker thresholds.
- At most `C₀ m` pieces: `hpieces`.
- Each tile belongs to at most `C₀` pieces: `hmult` counts the indexed incidence fiber.
- `|T| ≥ Bm`: `hmass`.
- Retain every row of length at least `L`: `retainedRows` is the exact filter, not an existential choice.
- Uncovered tiles: `rowRemainder` removes the union of all retained rows from `T`.
- `|T₀| ≤ C₀Lm`: first conjunct.
- `C₀Lm ≤ (C₀L/B)|T|`: second conjunct.
- `kL ≤ Σ|J_j|`: third conjunct, with the retained index count for `k`.
- `Σ|J_j| ≤ C₀|T|`: fourth conjunct.
- No choices: retained indices and remainder are defined canonically from the given cover.
- This is a cover-level estimate; connectedness and a containing full-plane tiling from the enclosing
  proposition are not needed in its proof.

The straight-tube declarations and their statements are supplied below and in `GeometryTube`.
-/

/-!
## `lem:straight-tube#path-structure`, the proof of Lemma 3.3 [`lem:straight-tube`]

```lean
theorem straightTube_pathStructure (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ φ) :
    (∀ p, midpointPermutation φ hφ J.orientation J.direction p ≠ p ↔
      ActiveMidpoint φ J.orientation J.direction p) ∧
    (∀ p, ActiveMidpoint φ J.orientation J.direction p →
      Function.Injective (midpointPath φ hφ J.orientation J.direction p) ∧
      (∀ n, ActiveMidpoint φ J.orientation J.direction
          (midpointPath φ hφ J.orientation J.direction p n) ∧
        rowTime J.orientation J.direction
          (midpointPath φ hφ J.orientation J.direction p n) =
            rowTime J.orientation J.direction p + n) ∧
      Antitone (fun n => rowLevel J.orientation J.direction
        (midpointPath φ hφ J.orientation J.direction p n))) ∧
    (∀ p q, ActiveMidpoint φ J.orientation J.direction p →
      ActiveMidpoint φ J.orientation J.direction q →
      rowTime J.orientation J.direction p = rowTime J.orientation J.direction q →
      rowLevel J.orientation J.direction p < rowLevel J.orientation J.direction q →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) * (rowLevel J.orientation J.direction p : ℝ) +
            s * (rowLevel J.orientation J.direction
              (midpointPermutation φ hφ J.orientation J.direction p) : ℝ) <
          (1 - s) * (rowLevel J.orientation J.direction q : ℝ) +
            s * (rowLevel J.orientation J.direction
              (midpointPermutation φ hφ J.orientation J.direction q) : ℝ)) ∧
    (∀ n : ℕ, n ≤ J.length →
      midpointPath φ hφ J.orientation J.direction J.pathStart (n : ℤ) =
        J.pathStart + n • rowStep J.orientation J.direction) ∧
    (∀ n : ℕ, n < J.length →
      ActiveMidpoint φ J.orientation J.direction
        (J.pathStart + n • rowStep J.orientation J.direction) ∧
      midpointPermutation φ hφ J.orientation J.direction
          (J.pathStart + n • rowStep J.orientation J.direction) =
        J.pathStart + (n + 1) • rowStep J.orientation J.direction) ∧
    rowExceptionalOrientation J.orientation J.direction ≠ J.orientation
```

- Every full-plane tiling: `φ` and `hφ : IsPerfectHoneycombMatching φ`.
- Given straight row of identical lozenges: `J : StraightRow`; `J.tile` translates one honeycomb
  edge by one of its two edge directions; `hJ` puts all those tiles in `φ`.
- The other orientation `b`: `rowExceptionalOrientation J.orientation J.direction`; it is a
  fixed table depending only on those two row data, and the last conjunct says it differs from `a`.
- Join common-direction edge midpoints: `midpointPermutation` is the unique matching
  continuation of the common edge indexed by its incident black triangle. `commonDirectionMidpoint`
  gives its actual t-coordinate position; `tileIncoming` gives the endpoint on each tile.
- Unique continuation in both directions: `midpointPermutation` has type `Equiv.Perm HexCoord`.
- Third orientation not visited: first conjunct and `ActiveMidpoint`, which excludes exactly the
  tiles of `rowThirdOrientation`. Fixed points are excluded from active paths.
- Bi-infinite paths without repeated vertices: second conjunct gives an injective integer-indexed
  path for each active midpoint, active at every integer time, with time equal to the parameter.
- Paths do not cross: third conjunct gives strict order at every real interpolation parameter
  between successive integer times. Equal time and equal level identify a unique midpoint by
  `rowCoordinates_injective`; sharing a midpoint identifies the same orbit by `midpointPath_meet`.
- Row is a segment of a single path: fourth conjunct identifies every row vertex with its position
  on the orbit through `J.pathStart`; the fifth gives each actual row step and its activity.
- Exactly `ℓ` consecutive `a` steps: `n < J.length` and the `rowStep` displacement in the fifth
  conjunct, together with `StraightRow.tile_adj`; the fourth includes both segment endpoints.
- The zero-length row has no steps; its row-step clauses are vacuous, without adding a premise.
- Sheared coordinates: `midpointStep_coordinates` and `midpointStep_uv` prove the source step
  vectors `(1,1)` and `(1,-1)` and the nonincreasing level coordinate.
-/

end TiltedIsing.Impl.Lozenge

end
