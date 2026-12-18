-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Honeycomb
public import TiltedIsing.Impl.Tetris.Charge
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Projected plaquettes and lozenge matchings

The lattice coordinates are `diagProj x = (x₁-x₃,x₂-x₃)` from `Tetris.Basic`. The three
projected cube faces are the black-white triangle pairs specified in
§2 [`sec:tetris`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- The projected lozenge of the disagreement plaquette based at `c` with normal `i`.

With `p = diagProj c`, its three cases are `B(p)`–`W(p-(0,1))`,
`B(p-(1,0))`–`W(p)`, and `B(p-(1,1))`–`W(p-(1,1))` for `i=0,1,2`, respectively
(§2 [`sec:tetris`]). -/
def plaquetteEdge (c : ℤ × ℤ × ℤ) (i : Fin 3) : HexVertex × HexVertex :=
  let p := diagProj c
  match i with
  | 0 => (blackVertex p, whiteVertex (p - (0, 1)))
  | 1 => (blackVertex (p - (1, 0)), whiteVertex p)
  | 2 => (blackVertex (p - (1, 1)), whiteVertex (p - (1, 1)))

/-- Every projected plaquette is a honeycomb edge of its coordinate orientation. -/
theorem plaquetteEdge_adj (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    honeycomb.Adj (plaquetteEdge c i).1 (plaquetteEdge c i).2 := by
  let p := diagProj c
  fin_cases i
  · change honeycomb.Adj (blackVertex p) (whiteVertex (p - (0, 1)))
    rw [honeycomb_adj_black_iff]
    exact ⟨0, rfl⟩
  · change honeycomb.Adj (blackVertex (p - (1, 0))) (whiteVertex p)
    rw [honeycomb_adj_black_iff]
    refine ⟨1, ?_⟩
    congr 1
    apply Prod.ext <;> simp [honeycombNeighborCoord] <;> ring
  · change honeycomb.Adj (blackVertex (p - (1, 1))) (whiteVertex (p - (1, 1)))
    rw [honeycomb_adj_black_iff]
    exact ⟨2, rfl⟩

/-- The honeycomb orientation of a projected plaquette is its coordinate normal. -/
theorem plaquetteEdge_orientation (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    edgeOrientation (plaquetteEdge c i).1 (plaquetteEdge c i).2 = i := by
  let p := diagProj c
  fin_cases i
  · simpa [plaquetteEdge, p, honeycombNeighborCoord] using
      edgeOrientation_blackNeighbor p 0
  · change edgeOrientation (blackVertex (p - (1, 0))) (whiteVertex p) = 1
    convert edgeOrientation_blackNeighbor (p - (1, 0)) 1 using 1
    congr 1
    apply Prod.ext <;> simp [honeycombNeighborCoord] <;> ring
  · simpa [plaquetteEdge, p, honeycombNeighborCoord] using
      edgeOrientation_blackNeighbor (p - (1, 1)) 2

/-- Monotonicity of a three-dimensional configuration in all coordinate directions. -/
def Monotone3 (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c i, σ c = true → σ (c - TiltedIsing.unitVec i) = true

/-- A bond is a surface plaquette when its lower cube is occupied and the next cube is vacant.
(§2 [`sec:tetris`]). -/
def IsSurfacePlaquette (σ : ℤ × ℤ × ℤ → Bool) (c : ℤ × ℤ × ℤ) (i : Fin 3) : Prop :=
  σ c = true ∧ σ (c + TiltedIsing.unitVec i) = false

/-- The subtype of disagreement plaquettes of `σ`. -/
def SurfacePlaquette (σ : ℤ × ℤ × ℤ → Bool) :=
  {q : (ℤ × ℤ × ℤ) × Fin 3 // IsSurfacePlaquette σ q.1 q.2}

/-- Raise the three coordinates by prescribed integer amounts. -/
private def cubeRaise (c : ℤ × ℤ × ℤ) (m n l : ℤ) : ℤ × ℤ × ℤ :=
  (c.1 + m, c.2.1 + n, c.2.2 + l)

/-- A diagonal fiber is parametrized by its first two projected coordinates and third coordinate.
-/
private def diagonalCube (p : HexCoord) (k : ℤ) : ℤ × ℤ × ℤ :=
  (p.1 + k, p.2 + k, k)

/-- A monotone configuration propagates occupancy from a raised cube to every coordinatewise
lower cube. -/
private theorem monotone3_drop_step (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (c : ℤ × ℤ × ℤ) (i : Fin 3) (hc : σ (c + TiltedIsing.unitVec i) = true) :
    σ c = true := by
  have h := hσ (c + TiltedIsing.unitVec i) i hc
  simpa using h

/-- Repeatedly lowering one coordinate preserves occupancy in a monotone configuration. -/
private theorem monotone3_drop_n (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (c : ℤ × ℤ × ℤ) (i : Fin 3) (n : ℕ)
    (hc : σ (c + (n : ℤ) • TiltedIsing.unitVec i) = true) : σ c = true := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
      have hmul : c + ((n + 1 : ℕ) : ℤ) • TiltedIsing.unitVec i =
          (c + (n : ℤ) • TiltedIsing.unitVec i) + TiltedIsing.unitVec i := by
        ext <;> simp [TiltedIsing.unitVec] <;> ring
      have hstep : σ ((c + (n : ℤ) • TiltedIsing.unitVec i) +
          TiltedIsing.unitVec i) = true := hmul ▸ hc
      exact ih (monotone3_drop_step σ hσ _ i hstep)

/-- Componentwise lowering preserves occupancy in a monotone configuration. -/
private theorem monotone3_drop_raise (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (c : ℤ × ℤ × ℤ) (m n l : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l)
    (hc : σ (cubeRaise c m n l) = true) : σ c = true := by
  have h3 : σ (cubeRaise c m n 0) = true := by
    have heq : cubeRaise c m n l =
        cubeRaise c m n 0 + (l.toNat : ℤ) • TiltedIsing.unitVec 2 := by
      ext <;> simp [cubeRaise, TiltedIsing.unitVec, Int.toNat_of_nonneg hl]
    rw [heq] at hc
    exact monotone3_drop_n σ hσ _ 2 l.toNat hc
  have h2 : σ (cubeRaise c m 0 0) = true := by
    have heq : cubeRaise c m n 0 =
        cubeRaise c m 0 0 + (n.toNat : ℤ) • TiltedIsing.unitVec 1 := by
      ext <;> simp [cubeRaise, TiltedIsing.unitVec, Int.toNat_of_nonneg hn]
    rw [heq] at h3
    exact monotone3_drop_n σ hσ _ 1 n.toNat h3
  have h1 : σ (cubeRaise c 0 0 0) = true := by
    have heq : cubeRaise c m 0 0 =
        cubeRaise c 0 0 0 + (m.toNat : ℤ) • TiltedIsing.unitVec 0 := by
      ext <;> simp [cubeRaise, TiltedIsing.unitVec, Int.toNat_of_nonneg hm]
    rw [heq] at h2
    exact monotone3_drop_n σ hσ _ 0 m.toNat h2
  simpa [cubeRaise] using h1

/-- Diagonal fibers have occupied and vacant tails when one coordinate direction has fiber ends.
-/
private theorem diagonalPath_hasEnds (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (hends : HasFiberEnds 0 σ) (p : HexCoord) :
    HasEnds (fun k : ℤ => σ (diagonalCube p k)) := by
  rcases hends (p.1, p.2, 0) with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  let low := min (L - 1 - p.1) 0
  let high := max (R - p.1) 0
  refine ⟨⟨low, ?_⟩, ⟨high, ?_⟩⟩
  · intro k hk
    have hkL : k ≤ L - 1 - p.1 := by dsimp [low] at hk; omega
    have hk0 : k ≤ 0 := by dsimp [low] at hk; omega
    have hbase : σ (L - 1, p.2, 0) = true := by
      have hh := hL (L - 1) (by omega)
      simpa [fiber, setCubeCoord] using hh
    have hc : σ (cubeRaise (diagonalCube p k) (L - 1 - p.1 - k) (-k) (-k)) = true := by
      simpa [cubeRaise, diagonalCube] using hbase
    exact monotone3_drop_raise σ hσ (diagonalCube p k) (L - 1 - p.1 - k) (-k) (-k)
      (by omega) (by omega) (by omega) hc
  · intro k hk
    have hkR : R - p.1 ≤ k := by dsimp [high] at hk; omega
    have hk0 : 0 ≤ k := by dsimp [high] at hk; omega
    have hbase : σ (R, p.2, 0) = false := by
      have hh := hR R le_rfl
      simpa [fiber, setCubeCoord] using hh
    have hc : σ (diagonalCube p k) = true → σ (R, p.2, 0) = true := by
      intro hc
      have hraise : cubeRaise (R, p.2, 0) (p.1 + k - R) k k =
          diagonalCube p k := by
        simp [cubeRaise, diagonalCube]
      exact monotone3_drop_raise σ hσ (R, p.2, 0) (p.1 + k - R) k k
        (by omega) hk0 hk0 (hraise ▸ hc)
    have hnot : σ (diagonalCube p k) ≠ true := by
      intro hc'
      have htrue := hc hc'
      rw [hbase] at htrue
      cases htrue
    cases hv : σ (diagonalCube p k) <;> simp_all

/-- A monotone configuration is antitone along each diagonal fiber. -/
private theorem diagonalPath_true_antitone (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : Monotone3 σ) (p : HexCoord) :
    Antitone (fun k : ℤ => σ (diagonalCube p k) = true) := by
  apply antitone_int_of_succ_le
  intro k
  have hstep : σ (diagonalCube p (k + 1)) = true → σ (diagonalCube p k) = true := by
    intro hc
    have heq : diagonalCube p (k + 1) = cubeRaise (diagonalCube p k) 1 1 1 := by
      ext <;> simp [diagonalCube, cubeRaise] <;> ring
    rw [heq] at hc
    exact monotone3_drop_raise σ hσ (diagonalCube p k) 1 1 1 (by omega) (by omega)
      (by omega) hc
  exact hstep

/-- An antitone binary sequence with prescribed tails has one true-to-false step. -/
private theorem existsUnique_true_false_step (f : ℤ → Bool) (hends : HasEnds f)
    (hanti : Antitone (fun k : ℤ => f k = true)) :
    ∃! k : ℤ, f k = true ∧ f (k + 1) = false := by
  rcases hends with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  have hnonempty : ∃ z : ℤ, f z = false := ⟨R, hR R le_rfl⟩
  have hbounded : ∃ b : ℤ, ∀ z, f z = false → b ≤ z := by
    refine ⟨L, fun z hz => ?_⟩
    by_contra hnot
    have hzlt : z < L := lt_of_not_ge hnot
    rw [hL z hzlt] at hz
    cases hz
  obtain ⟨m, hm, hleast⟩ := Int.exists_least_of_bdd hbounded hnonempty
  have hmPrev : f (m - 1) = true := by
    have hnot : f (m - 1) ≠ false := by
      intro hf
      have hle := hleast (m - 1) hf
      omega
    cases hf : f (m - 1) <;> simp_all
  refine ⟨m - 1, ⟨hmPrev, ?_⟩, ?_⟩
  · simpa using hm
  · intro k hk
    have hkle : m ≤ k + 1 := hleast (k + 1) hk.2
    have hmk : m - 1 ≤ k := by omega
    have hklt : k < m := by
      by_contra hnot
      have hle : m ≤ k := le_of_not_gt hnot
      have hbad : f m = true := hanti hle hk.1
      rw [hm] at hbad
      cases hbad
    omega

/-- The coordinate order around a black triangle is `e₁,e₂,e₃`; around a white triangle it is
`e₂,e₁,e₃`. -/
private def trianglePathDirection (isBlack : Bool) : Fin 3 → Fin 3 :=
  if isBlack then ![0, 1, 2] else ![1, 0, 2]

/-- The successive cubes whose bonds project to edges incident to one triangle. -/
private def trianglePathCube (isBlack : Bool) (p : HexCoord) (k : ℤ) : Fin 4 →
    ℤ × ℤ × ℤ :=
  let c := diagonalCube p k
  let e₀ := TiltedIsing.unitVec (trianglePathDirection isBlack 0)
  let e₁ := TiltedIsing.unitVec (trianglePathDirection isBlack 1)
  let e₂ := TiltedIsing.unitVec (trianglePathDirection isBlack 2)
  ![c, c + e₀, c + e₀ + e₁, c + e₀ + e₁ + e₂]

/-- The starting cube and orientation of the `i`-th candidate plaquette at a triangle. -/
private def trianglePathBondCube (isBlack : Bool) (p : HexCoord) (k : ℤ) (i : Fin 3) :
    ℤ × ℤ × ℤ := trianglePathCube isBlack p k i.castSucc

private theorem trianglePath_step (isBlack : Bool) (p : HexCoord) (k : ℤ) (i : Fin 3) :
    trianglePathCube isBlack p k i.castSucc +
      TiltedIsing.unitVec (trianglePathDirection isBlack i) =
    trianglePathCube isBlack p k i.succ := by
  fin_cases isBlack <;> fin_cases i <;>
    ext <;> simp [trianglePathCube, trianglePathDirection, diagonalCube,
      TiltedIsing.unitVec] <;> ring

private theorem trianglePath_step0 (isBlack : Bool) (p : HexCoord) (k : ℤ) :
    trianglePathCube isBlack p k 0 + TiltedIsing.unitVec (trianglePathDirection isBlack 0) =
      trianglePathCube isBlack p k 1 := by
  simpa using trianglePath_step isBlack p k 0

private theorem trianglePath_step1 (isBlack : Bool) (p : HexCoord) (k : ℤ) :
    trianglePathCube isBlack p k 1 + TiltedIsing.unitVec (trianglePathDirection isBlack 1) =
      trianglePathCube isBlack p k 2 := by
  simpa using trianglePath_step isBlack p k 1

private theorem trianglePath_step2 (isBlack : Bool) (p : HexCoord) (k : ℤ) :
    trianglePathCube isBlack p k 2 + TiltedIsing.unitVec (trianglePathDirection isBlack 2) =
      trianglePathCube isBlack p k 3 := by
  simpa using trianglePath_step isBlack p k 2

private theorem trianglePath_first (isBlack : Bool) (p : HexCoord) (k : ℤ) :
    trianglePathCube isBlack p k 0 = diagonalCube p k := by
  simp [trianglePathCube, diagonalCube]

private theorem trianglePath_last (isBlack : Bool) (p : HexCoord) (k : ℤ) :
    trianglePathCube isBlack p k 3 = diagonalCube p (k + 1) := by
  fin_cases isBlack <;>
    ext <;> simp [trianglePathCube, trianglePathDirection, diagonalCube,
      TiltedIsing.unitVec] <;> ring

/-- The pair of honeycomb triangles of a path candidate lozenge. The target triangle is first for
black vertices and second for white vertices. -/
private def trianglePathEdge (isBlack : Bool) (p : HexCoord) (i : Fin 3) :
    HexVertex × HexVertex :=
  let orientation := trianglePathDirection isBlack i
  if isBlack then
    (blackVertex p, whiteVertex (honeycombNeighborCoord p orientation))
  else
    (blackVertex (honeycombWhiteNeighborCoord p orientation), whiteVertex p)

/-- The black or white triangle at the target coordinate. -/
private def triangleVertex (isBlack : Bool) (p : HexCoord) : HexVertex :=
  if isBlack then blackVertex p else whiteVertex p

private theorem trianglePath_plaquetteEdge (isBlack : Bool) (p : HexCoord) (k : ℤ)
    (i : Fin 3) :
    plaquetteEdge (trianglePathBondCube isBlack p k i)
      (trianglePathDirection isBlack i) = trianglePathEdge isBlack p i := by
  fin_cases isBlack <;> fin_cases i <;>
    ext <;> simp [trianglePathBondCube, trianglePathCube, trianglePathDirection, trianglePathEdge,
      plaquetteEdge, diagonalCube, diagProj, honeycombNeighborCoord,
      honeycombWhiteNeighborCoord, blackVertex, whiteVertex,
      TiltedIsing.unitVec] <;> ring

/-- Any projected plaquette incident to a triangle is one of the three path candidates at that
triangle. -/
private theorem plaquetteEdge_incident_path (c : ℤ × ℤ × ℤ) (i : Fin 3)
    (isBlack : Bool) (p : HexCoord)
    (h : (plaquetteEdge c i).1 = triangleVertex isBlack p ∨
      (plaquetteEdge c i).2 = triangleVertex isBlack p) :
    ∃ j : Fin 3,
      c = trianglePathBondCube isBlack p c.2.2 j ∧
        i = trianglePathDirection isBlack j := by
  rcases c with ⟨x, y, z⟩
  rcases p with ⟨a, b⟩
  cases isBlack with
  | false =>
      fin_cases i
      · refine ⟨1, ?_, ?_⟩
        · simp [plaquetteEdge, triangleVertex, trianglePathBondCube, trianglePathCube,
            trianglePathDirection, diagonalCube, diagProj, honeycombWhiteNeighborCoord,
            blackVertex, whiteVertex, TiltedIsing.unitVec, Prod.mk.injEq] at h ⊢ <;> omega
        · rfl
      · refine ⟨0, ?_, ?_⟩
        · simp [plaquetteEdge, triangleVertex, trianglePathBondCube, trianglePathCube,
            trianglePathDirection, diagonalCube, diagProj, honeycombWhiteNeighborCoord,
            blackVertex, whiteVertex, TiltedIsing.unitVec, Prod.mk.injEq] at h ⊢ <;> omega
        · rfl
      · refine ⟨2, ?_, ?_⟩
        · simp [plaquetteEdge, triangleVertex, trianglePathBondCube, trianglePathCube,
            trianglePathDirection, diagonalCube, diagProj, honeycombWhiteNeighborCoord,
            blackVertex, whiteVertex, TiltedIsing.unitVec, Prod.mk.injEq] at h ⊢ <;> omega
        · rfl
  | true =>
      fin_cases i
      · refine ⟨0, ?_, ?_⟩
        · simp [plaquetteEdge, triangleVertex, trianglePathBondCube, trianglePathCube,
            trianglePathDirection, diagonalCube, diagProj, honeycombNeighborCoord,
            blackVertex, whiteVertex, TiltedIsing.unitVec, Prod.mk.injEq] at h ⊢ <;> omega
        · rfl
      · refine ⟨1, ?_, ?_⟩
        · simp [plaquetteEdge, triangleVertex, trianglePathBondCube, trianglePathCube,
            trianglePathDirection, diagonalCube, diagProj, honeycombNeighborCoord,
            blackVertex, whiteVertex, TiltedIsing.unitVec, Prod.mk.injEq] at h ⊢ <;> omega
        · rfl
      · refine ⟨2, ?_, ?_⟩
        · simp [plaquetteEdge, triangleVertex, trianglePathBondCube, trianglePathCube,
            trianglePathDirection, diagonalCube, diagProj, honeycombNeighborCoord,
            blackVertex, whiteVertex, TiltedIsing.unitVec, Prod.mk.injEq] at h ⊢ <;> omega
        · rfl

/-- In a three-step decreasing Boolean path from occupied to vacant, exactly one step is a
disagreement. -/
private theorem existsUnique_true_false_step_fin (f : Fin 4 → Bool)
    (hdown : ∀ i : Fin 3, f i.succ = true → f i.castSucc = true)
    (hfirst : f 0 = true) (hlast : f 3 = false) :
    ∃! i : Fin 3, f i.castSucc = true ∧ f i.succ = false := by
  by_cases h1 : f 1 = true
  · by_cases h2 : f 2 = true
    · have hmid : f 2 = true ∧ f 3 = false := ⟨h2, hlast⟩
      refine ⟨2, hmid, ?_⟩
      intro j hj
      fin_cases j <;> simp_all
    · have h2false : f 2 = false := by cases hf : f 2 <;> simp_all
      have hmid : f 1 = true ∧ f 2 = false := ⟨h1, h2false⟩
      refine ⟨1, hmid, ?_⟩
      intro j hj
      fin_cases j <;> simp_all
  · have h1false : f 1 = false := by cases hf : f 1 <;> simp_all
    have h2false : f 2 = false := by
      cases hf : f 2 with
      | false => rfl
      | true =>
        have := hdown 1 hf
        have hcontr : f 1 = true := by simpa using this
        rw [h1false] at hcontr
        cases hcontr
    refine ⟨0, ⟨hfirst, h1false⟩, ?_⟩
    intro j hj
    fin_cases j <;> simp_all

/-- A vacant cube forces every coordinatewise higher cube to be vacant. -/
private theorem monotone3_false_step (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (c : ℤ × ℤ × ℤ) (i : Fin 3) (hc : σ c = false) :
    σ (c + TiltedIsing.unitVec i) = false := by
  cases hn : σ (c + TiltedIsing.unitVec i) with
  | false => rfl
  | true =>
      have h := monotone3_drop_step σ hσ c i hn
      rw [hc] at h
      cases h

/-- A surface bond on a triangle path forces the whole diagonal path to cross at its level. -/
private theorem pathBond_implies_diagonalTransition (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : Monotone3 σ) (isBlack : Bool) (p : HexCoord) (k : ℤ) (i : Fin 3)
    (hbond : IsSurfacePlaquette σ (trianglePathBondCube isBlack p k i)
      (trianglePathDirection isBlack i)) :
    σ (diagonalCube p k) = true ∧ σ (diagonalCube p (k + 1)) = false := by
  rcases hbond with ⟨hbondTrue, hbondFalse⟩
  have hstart : σ (trianglePathCube isBlack p k i.castSucc) = true := hbondTrue
  have hnext : σ (trianglePathCube isBlack p k i.succ) = false := by
    rw [← trianglePath_step]
    exact hbondFalse
  fin_cases i
  · constructor
    · simpa [trianglePath_first] using hstart
    · have hf1 : σ (trianglePathCube isBlack p k 1) = false := by simpa using hnext
      have hf2 := monotone3_false_step σ hσ (trianglePathCube isBlack p k 1)
        (trianglePathDirection isBlack 1) hf1
      have hf2' : σ (trianglePathCube isBlack p k 2) = false := by
        rw [trianglePath_step1] at hf2
        exact hf2
      have hf3 := monotone3_false_step σ hσ (trianglePathCube isBlack p k 2)
        (trianglePathDirection isBlack 2) hf2'
      have hf3' : σ (trianglePathCube isBlack p k 3) = false := by
        rw [trianglePath_step2] at hf3
        exact hf3
      simpa [trianglePath_last] using hf3'
  · constructor
    · have ht1 : σ (trianglePathCube isBlack p k 1) = true := by simpa using hstart
      have hraise0 : σ (trianglePathCube isBlack p k 0 +
          TiltedIsing.unitVec (trianglePathDirection isBlack 0)) = true := by
        rw [trianglePath_step0]
        exact ht1
      have ht0 := monotone3_drop_step σ hσ (trianglePathCube isBlack p k 0)
        (trianglePathDirection isBlack 0) hraise0
      simpa [trianglePath_first] using ht0
    · have hf2 : σ (trianglePathCube isBlack p k 2) = false := by simpa using hnext
      have hf3 := monotone3_false_step σ hσ (trianglePathCube isBlack p k 2)
        (trianglePathDirection isBlack 2) hf2
      have hf3' : σ (trianglePathCube isBlack p k 3) = false := by
        rw [trianglePath_step2] at hf3
        exact hf3
      simpa [trianglePath_last] using hf3'
  · constructor
    · have ht2 : σ (trianglePathCube isBlack p k 2) = true := by simpa using hstart
      have hraise1 : σ (trianglePathCube isBlack p k 1 +
          TiltedIsing.unitVec (trianglePathDirection isBlack 1)) = true := by
        rw [trianglePath_step1]
        exact ht2
      have ht1 := monotone3_drop_step σ hσ (trianglePathCube isBlack p k 1)
        (trianglePathDirection isBlack 1) hraise1
      have hraise0 : σ (trianglePathCube isBlack p k 0 +
          TiltedIsing.unitVec (trianglePathDirection isBlack 0)) = true := by
        rw [trianglePath_step0]
        exact ht1
      have ht0 := monotone3_drop_step σ hσ (trianglePathCube isBlack p k 0)
        (trianglePathDirection isBlack 0) hraise0
      simpa [trianglePath_first] using ht0
    · simpa [trianglePath_last] using hnext

/-- A path candidate is a disagreement plaquette exactly when its path step is a Boolean
true-to-false transition. -/
private theorem pathBond_iff_transition (σ : ℤ × ℤ × ℤ → Bool) (isBlack : Bool)
    (p : HexCoord) (k : ℤ) (i : Fin 3) :
    IsSurfacePlaquette σ (trianglePathBondCube isBlack p k i)
      (trianglePathDirection isBlack i) ↔
    σ (trianglePathCube isBlack p k i.castSucc) = true ∧
      σ (trianglePathCube isBlack p k i.succ) = false := by
  constructor
  · rintro ⟨hstart, hfinish⟩
    refine ⟨hstart, ?_⟩
    change σ (trianglePathCube isBlack p k i.castSucc +
      TiltedIsing.unitVec (trianglePathDirection isBlack i)) = false at hfinish
    rw [trianglePath_step] at hfinish
    exact hfinish
  · rintro ⟨hstart, hfinish⟩
    refine ⟨hstart, ?_⟩
    change σ (trianglePathCube isBlack p k i.castSucc +
      TiltedIsing.unitVec (trianglePathDirection isBlack i)) = false
    rw [trianglePath_step]
    exact hfinish

/-- Each triangle has exactly one surface plaquette in its three-step local path. -/
private theorem existsUnique_pathSurfacePlaquette (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : Monotone3 σ) (hends : ∀ i : Fin 3, HasFiberEnds i σ)
    (isBlack : Bool) (p : HexCoord) :
    ∃! q : ℤ × Fin 3,
      IsSurfacePlaquette σ (trianglePathBondCube isBlack p q.1 q.2)
        (trianglePathDirection isBlack q.2) := by
  let f : ℤ → Bool := fun k => σ (diagonalCube p k)
  obtain ⟨k, hk, hkuniq⟩ := existsUnique_true_false_step f
    (diagonalPath_hasEnds σ hσ (hends 0) p)
    (diagonalPath_true_antitone σ hσ p)
  let g : Fin 4 → Bool := fun n => σ (trianglePathCube isBlack p k n)
  have hdown : ∀ i : Fin 3, g i.succ = true → g i.castSucc = true := by
    intro i hi
    have hnext : σ (trianglePathCube isBlack p k i.castSucc +
        TiltedIsing.unitVec (trianglePathDirection isBlack i)) = true := by
      rw [trianglePath_step]
      exact hi
    exact monotone3_drop_step σ hσ _ _ hnext
  have hfirst : g 0 = true := by
    simpa [g, trianglePath_first] using hk.1
  have hlast : g 3 = false := by
    simpa [g, trianglePath_last] using hk.2
  obtain ⟨i, hi, hiuniq⟩ := existsUnique_true_false_step_fin g hdown hfirst hlast
  refine ⟨(k, i), (pathBond_iff_transition σ isBlack p k i).2 hi, ?_⟩
  intro q hq
  rcases q with ⟨qk, qi⟩
  have hdiag := pathBond_implies_diagonalTransition σ hσ isBlack p qk qi hq
  have hk' : qk = k := hkuniq qk hdiag
  subst qk
  have htrans := (pathBond_iff_transition σ isBlack p k qi).1 hq
  have hi' : qi = i := hiuniq qi htrans
  exact Prod.ext rfl hi'

/-- Every black or white triangle is incident to exactly one disagreement plaquette of a monotone
surface with fiber ends. -/
private theorem triangle_has_unique_surfacePlaquette (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : Monotone3 σ) (hends : ∀ i : Fin 3, HasFiberEnds i σ)
    (isBlack : Bool) (p : HexCoord) :
    ∃! q : SurfacePlaquette σ,
      triangleVertex isBlack p = (plaquetteEdge q.1.1 q.1.2).1 ∨
        triangleVertex isBlack p = (plaquetteEdge q.1.1 q.1.2).2 := by
  obtain ⟨ki, hki, hkiuniq⟩ :=
    existsUnique_pathSurfacePlaquette σ hσ hends isBlack p
  rcases ki with ⟨k, i⟩
  let q : SurfacePlaquette σ :=
    ⟨(trianglePathBondCube isBlack p k i, trianglePathDirection isBlack i), hki⟩
  refine ⟨q, ?_, ?_⟩
  · have hpath : plaquetteEdge q.1.1 q.1.2 = trianglePathEdge isBlack p i := by
      exact trianglePath_plaquetteEdge isBlack p k i
    have htarget : triangleVertex isBlack p =
        (trianglePathEdge isBlack p i).1 ∨ triangleVertex isBlack p =
          (trianglePathEdge isBlack p i).2 := by
      cases isBlack <;> simp [triangleVertex, trianglePathEdge]
    simpa [q, hpath] using htarget
  · intro r hr
    obtain ⟨j, hcube, horient⟩ :=
      plaquetteEdge_incident_path r.1.1 r.1.2 isBlack p
        (by rcases hr with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
    have hrpath : IsSurfacePlaquette σ
        (trianglePathBondCube isBlack p r.1.1.2.2 j)
        (trianglePathDirection isBlack j) := by
      rw [← hcube, ← horient]
      exact r.2
    have hrki : (r.1.1.2.2, j) = (k, i) := hkiuniq (r.1.1.2.2, j) hrpath
    have hrk : r.1.1.2.2 = k := congrArg Prod.fst hrki
    have hrj : j = i := congrArg Prod.snd hrki
    apply Subtype.ext
    apply Prod.ext
    · calc
        r.1.1 = trianglePathBondCube isBlack p r.1.1.2.2 j := hcube
        _ = trianglePathBondCube isBlack p k i := by rw [hrk, hrj]
        _ = q.1.1 := rfl
    · calc
        r.1.2 = trianglePathDirection isBlack j := horient
        _ = trianglePathDirection isBlack i := by rw [hrj]
        _ = q.1.2 := rfl

/-- The image of a set of projected plaquettes is a perfect honeycomb matching when every edge is
a honeycomb edge and every triangle occurs in exactly one edge pair. -/
def IsPerfectHoneycombMatching (edges : Set (HexVertex × HexVertex)) : Prop :=
  (∀ e ∈ edges, honeycomb.Adj e.1 e.2) ∧
    ∀ v : HexVertex, ∃! e : HexVertex × HexVertex,
      e ∈ edges ∧ (v = e.1 ∨ v = e.2)

/-- The projected edge of a surface plaquette. -/
def surfacePlaquetteEdge (σ : ℤ × ℤ × ℤ → Bool) (q : SurfacePlaquette σ) :=
  plaquetteEdge q.1.1 q.1.2

/-- The image of all disagreement plaquettes of `σ` under diagonal projection. -/
def surfacePlaquetteImage (σ : ℤ × ℤ × ℤ → Bool) :
    Set (HexVertex × HexVertex) := Set.range (surfacePlaquetteEdge σ)

/-- The diagonal projection sends every unit plaquette of a monotone surface with fiber ends to
one tile of a perfect honeycomb matching (§2 [`sec:tetris`]). -/
theorem monotoneSurface_isPerfectMatching (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : Monotone3 σ) (hends : ∀ i : Fin 3, HasFiberEnds i σ) :
    Function.Injective (surfacePlaquetteEdge σ) ∧
      IsPerfectHoneycombMatching (surfacePlaquetteImage σ) := by
  constructor
  · intro q r heq
    let p := ((surfacePlaquetteEdge σ q).1).1
    have hqblack : (surfacePlaquetteEdge σ q).1 =
        blackVertex (surfacePlaquetteEdge σ q).1.1 := by
      rcases q with ⟨⟨c, i⟩, hqprop⟩
      fin_cases i <;> simp [surfacePlaquetteEdge, plaquetteEdge, blackVertex]
    have hqvertex : triangleVertex true p = (surfacePlaquetteEdge σ q).1 := by
      change blackVertex p = (surfacePlaquetteEdge σ q).1
      rw [hqblack]
    have hrvertex : triangleVertex true p = (surfacePlaquetteEdge σ r).1 := by
      rw [← heq]
      exact hqvertex
    have hq : triangleVertex true p = (surfacePlaquetteEdge σ q).1 ∨
        triangleVertex true p = (surfacePlaquetteEdge σ q).2 := Or.inl hqvertex
    have hr : triangleVertex true p = (surfacePlaquetteEdge σ r).1 ∨
        triangleVertex true p = (surfacePlaquetteEdge σ r).2 := Or.inl hrvertex
    obtain ⟨s, hs, hsu⟩ := triangle_has_unique_surfacePlaquette σ hσ hends true p
    have hqs : q = s := hsu q hq
    have hrs : r = s := hsu r hr
    exact hqs.trans hrs.symm
  · constructor
    · intro e he
      rcases he with ⟨q, rfl⟩
      exact plaquetteEdge_adj q.1.1 q.1.2
    · intro v
      let isBlack := v.2
      have hvertex : triangleVertex isBlack v.1 = v := by
        cases v with
        | mk p color => cases color <;> simp [isBlack, triangleVertex, blackVertex, whiteVertex]
      obtain ⟨q, hq, hqunique⟩ :=
        triangle_has_unique_surfacePlaquette σ hσ hends isBlack v.1
      refine ⟨surfacePlaquetteEdge σ q, ?_, ?_⟩
      · constructor
        · exact ⟨q, rfl⟩
        · rw [← hvertex]
          exact hq
      · intro e he
        rcases he with ⟨hrange, hrincident⟩
        rcases hrange with ⟨r, rfl⟩
        have hri : triangleVertex isBlack v.1 =
            (surfacePlaquetteEdge σ r).1 ∨ triangleVertex isBlack v.1 =
              (surfacePlaquetteEdge σ r).2 := by
          rw [hvertex]
          exact hrincident
        have hrq : r = q := hqunique r hri
        exact congrArg (surfacePlaquetteEdge σ) hrq

end TiltedIsing.Impl.Lozenge

end
