-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftFibersHeight

import Mathlib.Tactic

/-!
# Finite rooted diagonal patches determine physical heights

The deterministic finite-patch step of the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. A patch is represented by finitely many finite paths from
the marked horizontal face to the diagonal anchors of the requested physical squares. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- One lattice edge in the diagonal anchor plane. -/
def diagonalPatchAdj (p q : HexCoord) : Prop :=
  q = p + (1, 0) ∨ q = p - (1, 0) ∨ q = p + (0, 1) ∨ q = p - (0, 1)

/-- Finite path data in the four-neighbor diagonal anchor lattice. -/
inductive DiagonalPatchPath : HexCoord → HexCoord → Type
  | refl (p : HexCoord) : DiagonalPatchPath p p
  | tail {p q r : HexCoord} (h : diagonalPatchAdj q r)
      (path : DiagonalPatchPath p q) : DiagonalPatchPath p r

/-- The finite set of vertices visited by a path, including both endpoints. -/
def diagonalPatchPathVertices : {p q : HexCoord} →
    DiagonalPatchPath p q → Finset HexCoord
  | p, _, .refl _ => {p}
  | _, _, @DiagonalPatchPath.tail _ _ r _ path =>
      insert r (diagonalPatchPathVertices path)

/-- Connectedness within a finite diagonal patch, using only edges contained in the patch. -/
def DiagonalPatchConnectedWithin (W : Finset HexCoord) (root target : HexCoord) : Prop :=
  ∃ path : DiagonalPatchPath root target,
    ∀ p, p ∈ diagonalPatchPathVertices path → p ∈ W

/-- The lifted tile datum fixed at one diagonal anchor: orientation and integrated height. -/
def liftedDiagonalAnchorAgreement (M N : PlaneHoneycombMatching) (p : HexCoord) : Prop :=
  M.val (blackVertex p) = N.val (blackVertex p) ∧
    matchingHeight M p = matchingHeight N p

/-- Agreement of lifted-face data on every anchor of a finite diagonal patch. -/
def liftedDiagonalPatchAgreement (M N : PlaneHoneycombMatching)
    (W : Finset HexCoord) : Prop :=
  ∀ p ∈ W, liftedDiagonalAnchorAgreement M N p

private theorem diagonalPatchPath_root_mem {p q : HexCoord}
    (path : DiagonalPatchPath p q) : p ∈ diagonalPatchPathVertices path := by
  induction path with
  | refl => simp [diagonalPatchPathVertices]
  | tail hadj prev ih => simp [diagonalPatchPathVertices, ih]

private theorem diagonalPatchPath_target_mem {p q : HexCoord}
    (path : DiagonalPatchPath p q) : q ∈ diagonalPatchPathVertices path := by
  cases path with
  | refl => simp [diagonalPatchPathVertices]
  | tail hadj prev => simp [diagonalPatchPathVertices]

/-- Reverse a unit edge in the diagonal anchor lattice. -/
theorem diagonalPatchAdj_symm {p q : HexCoord} (h : diagonalPatchAdj p q) :
    diagonalPatchAdj q p := by
  rcases h with h | h | h | h
  · right
    rw [h]
    simp
  · left
    rw [h]
    simp
  · right; right; right
    rw [h]
    simp
  · right; right; left
    rw [h]
    simp

/-- Concatenate two finite diagonal paths at their common endpoint. -/
def diagonalPatchPathAppend {p q r : HexCoord} :
    DiagonalPatchPath p q → DiagonalPatchPath q r → DiagonalPatchPath p r
  | path, .refl _ => path
  | path, .tail h rest => .tail h (diagonalPatchPathAppend path rest)

/-- Build a path along the nonnegative part of a lattice line. -/
def diagonalLinePathPositive (f : ℤ → HexCoord)
    (hstep : ∀ k, diagonalPatchAdj (f k) (f (k + 1))) :
    (n : ℕ) → DiagonalPatchPath (f 0) (f n)
  | 0 => .refl _
  | n + 1 => .tail (hstep n) (diagonalLinePathPositive f hstep n)

/-- Build a path along the nonpositive part of a lattice line. -/
def diagonalLinePathNegative (f : ℤ → HexCoord)
    (hstep : ∀ k, diagonalPatchAdj (f k) (f (k + 1))) :
    (n : ℕ) → DiagonalPatchPath (f 0) (f (-n))
  | 0 => .refl _
  | n + 1 => by
      have hs := diagonalPatchAdj_symm (hstep (-(n : ℤ) - 1))
      have hprev : DiagonalPatchPath (f 0) (f (-(n : ℤ) - 1 + 1)) := by
        simpa only [sub_add_cancel] using diagonalLinePathNegative f hstep n
      have hnext := DiagonalPatchPath.tail hs hprev
      have hend : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by
        push_cast
        omega
      simpa only [hend] using hnext

/-- Build a finite path from `f 0` to any signed lattice point `f k`. -/
def diagonalLinePath (f : ℤ → HexCoord)
    (hstep : ∀ k, diagonalPatchAdj (f k) (f (k + 1))) (k : ℤ) :
    DiagonalPatchPath (f 0) (f k) := by
  by_cases hk : 0 ≤ k
  · let n := k.toNat
    have hn : (n : ℤ) = k := Int.toNat_of_nonneg hk
    simpa [hn] using diagonalLinePathPositive f hstep n
  · have hk' : 0 ≤ -k := by omega
    let n := (-k).toNat
    have hn : (n : ℤ) = -k := Int.toNat_of_nonneg hk'
    have hneg : -(n : ℤ) = k := by omega
    simpa [hneg] using diagonalLinePathNegative f hstep n

/-- Any two diagonal anchors can be joined by a finite path of unit lattice edges. -/
def diagonalPatchPath_exists (p q : HexCoord) : DiagonalPatchPath p q := by
  let fx : ℤ → HexCoord := fun k => (p.1 + k, p.2)
  have hxstep : ∀ k, diagonalPatchAdj (fx k) (fx (k + 1)) := by
    intro k
    left
    dsimp [fx]
    ext <;> simp <;> ring
  have hx := diagonalLinePath fx hxstep (q.1 - p.1)
  have hx' : DiagonalPatchPath p (q.1, p.2) := by
    simpa [fx] using hx
  let fy : ℤ → HexCoord := fun k => (q.1, p.2 + k)
  have hystep : ∀ k, diagonalPatchAdj (fy k) (fy (k + 1)) := by
    intro k
    right
    right
    left
    dsimp [fy]
    ext <;> simp <;> ring
  have hy := diagonalLinePath fy hystep (q.2 - p.2)
  have hy' : DiagonalPatchPath (q.1, p.2) q := by
    simpa [fy] using hy
  exact diagonalPatchPathAppend hx' hy'

private theorem monotoneColumnHeight_of_horizontalFace
    (σ : ℤ × ℤ × ℤ → Bool) (hmono : Monotone3 σ)
    (z : ℤ × ℤ) (h : ℤ)
    (hface : IsSurfacePlaquette σ (z.1, z.2, h - 1) 2) :
    TiltedIsing.columnHeight σ z = h := by
  have hbelow : ∀ n : ℕ, σ (z.1, z.2, h - 1 - (n : ℤ)) = true := by
    intro n
    induction n with
    | zero => simpa using hface.1
    | succ n ih =>
        have hs := hmono (z.1, z.2, h - 1 - (n : ℤ)) 2 ih
        have hcoord : h - 1 - ((n + 1 : ℕ) : ℤ) =
            h - 1 - (n : ℤ) - 1 := by push_cast; ring
        rw [hcoord]
        simpa [TiltedIsing.unitVec] using hs
  have hdescend : ∀ n : ℕ, σ (z.1, z.2, h + (n : ℤ)) = true →
      σ (z.1, z.2, h) = true := by
    intro n
    induction n with
    | zero => intro hs; simpa using hs
    | succ n ih =>
        intro hs
        have hp := hmono (z.1, z.2, h + ((n + 1 : ℕ) : ℤ)) 2 hs
        have hcoord : h + ((n + 1 : ℕ) : ℤ) - 1 = h + (n : ℤ) := by
          push_cast
          omega
        have hp' : σ (z.1, z.2, h + (n : ℤ)) = true := by
          rw [← hcoord]
          simpa [TiltedIsing.unitVec] using hp
        exact ih hp'
  have hfiber : fiber 2 σ (z.1, z.2, 0) = fun k : ℤ => decide (k < h) := by
    funext k
    by_cases hk : k < h
    · let n : ℕ := (h - 1 - k).toNat
      have hn : (n : ℤ) = h - 1 - k := by
        dsimp [n]
        rw [Int.toNat_of_nonneg]
        omega
      have hkeq : h - 1 - (n : ℤ) = k := by omega
      have hv := hbelow n
      rw [hkeq] at hv
      simp [fiber, setCubeCoord, hk, hv]
    · have hkh : h ≤ k := le_of_not_gt hk
      let n : ℕ := (k - h).toNat
      have hn : (n : ℤ) = k - h := by
        dsimp [n]
        rw [Int.toNat_of_nonneg]
        omega
      have hkeq : h + (n : ℤ) = k := by omega
      have hv : σ (z.1, z.2, k) = true → False := by
        intro htrue
        have hh := hdescend n (by simpa [hkeq] using htrue)
        have htop : σ (z.1, z.2, h) = false := by
          simpa [TiltedIsing.unitVec] using hface.2
        rw [htop] at hh
        cases hh
      have hfalse : σ (z.1, z.2, k) = false := by
        cases hval : σ (z.1, z.2, k) with
        | false => rfl
        | true => exact (hv hval).elim
      simp [fiber, setCubeCoord, hk, hfalse]
  rw [← charge_column_eq_columnHeight σ z, hfiber, charge_graphColumn]

/-- The finite-patch conclusion, conditional only on the graph-height conclusion supplied by the
fibers-height step. The witnesses are a finite set of diagonal anchors and finite path data from
the marked face to each target anchor. Agreement is required only on that finite set.
See the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
theorem positive_density_proper_lift_finite_patch_of_fiber_conclusions
    (M : PlaneHoneycombMatching)
    (hgraphM : IsGraphConfiguration (matchingSurface M))
    (F : Finset (ℤ × ℤ)) (root : HexCoord)
    (hroot : M.val (blackVertex root) = 2) :
    ∃ W : Finset HexCoord,
      root ∈ W ∧
      (∀ z ∈ F, Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
      (∀ z ∈ F, DiagonalPatchConnectedWithin W root
        (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
      (∀ N : PlaneHoneycombMatching,
        liftedDiagonalPatchAgreement M N W →
          ∀ z ∈ F,
            TiltedIsing.columnHeight (matchingSurface N) z =
              TiltedIsing.columnHeight (matchingSurface M) z) := by
  classical
  let anchor (z : ℤ × ℤ) := Classical.choose (horizontalFace_diagonalAnchor M hgraphM z)
  let routes := fun z : {z : ℤ × ℤ // z ∈ F} =>
    diagonalPatchPath_exists root (anchor z.val)
  let W := insert root (F.attach.biUnion fun z =>
    diagonalPatchPathVertices (routes z))
  have hanchor := fun z => Classical.choose_spec (horizontalFace_diagonalAnchor M hgraphM z)
  have hrootW : root ∈ W := by simp [W]
  have hanchorW (z : ℤ × ℤ) (hz : z ∈ F) : anchor z ∈ W := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨z, hz⟩, Finset.mem_attach _ _, ?_⟩
    exact diagonalPatchPath_target_mem (routes ⟨z, hz⟩)
  have hconnected (z : ℤ × ℤ) (hz : z ∈ F) :
      DiagonalPatchConnectedWithin W root (anchor z) := by
    let path := routes ⟨z, hz⟩
    have hsub : ∀ p, p ∈ diagonalPatchPathVertices path → p ∈ W := by
      intro p hp
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨⟨z, hz⟩, Finset.mem_attach _ _, hp⟩
    exact ⟨path, hsub⟩
  refine ⟨W, hrootW, ?_, ?_, ?_⟩
  · intro z hz
    exact hanchorW z hz
  · intro z hz
    exact hconnected z hz
  · intro N hagrees z hz
    let p := anchor z
    have hrootAgreement := hagrees root hrootW
    have hmarkedN : N.val (blackVertex root) = 2 := by
      rw [← hrootAgreement.1]
      exact hroot
    have hlocal := hagrees p (hanchorW z hz)
    have hmatch : matchingHeight M p = matchingHeight N p := hlocal.2
    have horient : N.val (blackVertex p) = 2 := by
      rw [← hlocal.1]
      exact (hanchor z).1
    have hheightM : matchingHeight M p =
        TiltedIsing.columnHeight (matchingSurface M) z - 1 := (hanchor z).2.1
    have hp1 : p.1 = z.1 - TiltedIsing.columnHeight (matchingSurface M) z :=
      (hanchor z).2.2.1
    have hp2 : p.2 = z.2 - TiltedIsing.columnHeight (matchingSurface M) z :=
      (hanchor z).2.2.2
    have hheightN : matchingHeight N p =
        TiltedIsing.columnHeight (matchingSurface M) z - 1 := by
      rw [← hmatch]
      exact hheightM
    have hfaceCube : matchingFaceCube N p =
        (z.1, z.2, TiltedIsing.columnHeight (matchingSurface M) z - 1) := by
      simp [matchingFaceCube, matchingCube, TiltedIsing.unitVec, horient,
        hheightN, hp1, hp2]
    have hfaceN : IsSurfacePlaquette (matchingSurface N)
        (z.1, z.2, TiltedIsing.columnHeight (matchingSurface M) z - 1) 2 := by
      have hs := matchingFaceCube_surface N p
      simpa [horient, hfaceCube] using hs
    exact monotoneColumnHeight_of_horizontalFace (matchingSurface N)
      (matchingSurface_monotone N) z
      (TiltedIsing.columnHeight (matchingSurface M) z) hfaceN

end TiltedIsing.Impl.Transfer

end
