-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationLocality
public import TiltedIsing.Impl.Lozenge.GeometryTorusBoundaryCut

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-! # Cut-open inverse chart for an RG torus

The translated fundamental cell is described in the real coordinates of its
period basis. On its open interior the quotient projection is injective, so
the restriction has an inverse chart. This is the global chart carrier used
after the boundary cut in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge

/-- The open fundamental cell in period coordinates, translated by `(a,b)`.
Its quotient image is the cut-open torus domain. -/
def rgTorusOpenCutCell (T : RGTorusShape) (a b : ℝ) : Set DiagonalPoint :=
  {x | a < (torusCutCoordinates T.basis x).1 ∧
    (torusCutCoordinates T.basis x).1 < a + 1 ∧
    b < (torusCutCoordinates T.basis x).2 ∧
    (torusCutCoordinates T.basis x).2 < b + 1}

/-- A half-open representative cell for a translated period parallelogram.
The half-open convention selects one representative on its boundary. -/
def rgTorusHalfOpenCutCell (T : RGTorusShape) (a b : ℝ) : Set DiagonalPoint :=
  {x | (torusCutCoordinates T.basis x).1 ∈ Set.Ico a (a + 1) ∧
    (torusCutCoordinates T.basis x).2 ∈ Set.Ico b (b + 1)}

/-- The quotient image of the open translated fundamental cell. -/
def rgTorusCutOpenDomain (T : RGTorusShape) (a b : ℝ) : Set (RGTorusPlane T) :=
  rgTorusProjection T '' rgTorusOpenCutCell T a b

private theorem torusCutCoordinates_sub (B : RGPeriodBasis) (x y : DiagonalPoint) :
    torusCutCoordinates B (x - y) =
      torusCutCoordinates B x - torusCutCoordinates B y := by
  apply Prod.ext <;> simp [torusCutCoordinates] <;> ring

/-- The inverse-coordinate reconstruction identity for a full-rank period
basis. -/
private theorem torusCutCoordinates_reconstruct (B : RGPeriodBasis) (x : DiagonalPoint) :
    ((torusCutCoordinates B x).1 * (B.a : ℝ) +
        (torusCutCoordinates B x).2 * (B.b : ℝ),
      (torusCutCoordinates B x).1 * (B.c : ℝ) +
        (torusCutCoordinates B x).2 * (B.d : ℝ)) = x := by
  apply Prod.ext
  · dsimp [torusCutCoordinates]
    linear_combination x.1 * B.left₁₁ + x.2 * B.left₁₂
  · dsimp [torusCutCoordinates]
    linear_combination x.1 * B.left₂₁ + x.2 * B.left₂₂

/-- The period basis vector with integer coordinates `(m,n)` belongs to its
generated period subgroup. -/
private def rgPeriodCombination (B : RGPeriodBasis) (m n : ℤ) : HexCoord :=
  (m * B.a + n * B.b, m * B.c + n * B.d)

private theorem rgPeriodVector_mem (B : RGPeriodBasis) (m n : ℤ) :
    rgPeriodCombination B m n ∈ rgPeriodLattice B := by
  change rgPeriodCombination B m n ∈ AddSubgroup.closure
    (Set.range fun i : Fin 2 => if i = 0 then (B.a, B.c) else (B.b, B.d))
  have ha : (B.a, B.c) ∈ AddSubgroup.closure
      (Set.range fun i : Fin 2 => if i = 0 then (B.a, B.c) else (B.b, B.d)) := by
    apply AddSubgroup.subset_closure
    exact ⟨0, by simp⟩
  have hb : (B.b, B.d) ∈ AddSubgroup.closure
      (Set.range fun i : Fin 2 => if i = 0 then (B.a, B.c) else (B.b, B.d)) := by
    apply AddSubgroup.subset_closure
    exact ⟨1, by simp⟩
  have hrepr : rgPeriodCombination B m n = m • (B.a, B.c) + n • (B.b, B.d) := by
    apply Prod.ext
    · change m * B.a + n * B.b = _
      simp
    · change m * B.c + n * B.d = _
      simp
  rw [hrepr]
  exact add_mem (AddSubgroup.zsmul_mem _ ha m) (AddSubgroup.zsmul_mem _ hb n)

/-- The inverse period coordinates of the integer basis vector are exactly
its integer coefficients. -/
private theorem torusCutCoordinates_periodVector (B : RGPeriodBasis) (m n : ℤ) :
    torusCutCoordinates B (realHex (rgPeriodCombination B m n)) =
      ((m : ℝ), (n : ℝ)) := by
  apply Prod.ext
  · dsimp [torusCutCoordinates, realHex, rgPeriodCombination]
    push_cast
    linear_combination (m : ℝ) * B.right₁₁ + (n : ℝ) * B.right₁₂
  · dsimp [torusCutCoordinates, realHex, rgPeriodCombination]
    push_cast
    linear_combination (m : ℝ) * B.right₂₁ + (n : ℝ) * B.right₂₂

/-- Every quotient point has a representative in a translated half-open
period cell. The representative is obtained by reducing both inverse period
coordinates modulo one and subtracting the corresponding lattice vector. -/
theorem rgTorus_exists_halfOpenCutRepresentative (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) :
    ∃ x : DiagonalPoint, x ∈ rgTorusHalfOpenCutCell T a b ∧
      rgTorusProjection T x = z := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z
  let hp : 0 < (1 : ℝ) := by norm_num
  let m := toIcoDiv hp a (torusCutCoordinates T.basis x).1
  let n := toIcoDiv hp b (torusCutCoordinates T.basis x).2
  let v := rgPeriodCombination T.basis m n
  let x' := x - realHex v
  have hcoord : torusCutCoordinates T.basis x' =
      (toIcoMod hp a (torusCutCoordinates T.basis x).1,
       toIcoMod hp b (torusCutCoordinates T.basis x).2) := by
    rw [torusCutCoordinates_sub, torusCutCoordinates_periodVector]
    apply Prod.ext
    · simp [m, toIcoMod, zsmul_eq_mul]
    · simp [n, toIcoMod, zsmul_eq_mul]
  have hmem : x' ∈ rgTorusHalfOpenCutCell T a b := by
    change (torusCutCoordinates T.basis x').1 ∈ Set.Ico a (a + 1) ∧
      (torusCutCoordinates T.basis x').2 ∈ Set.Ico b (b + 1)
    rw [hcoord]
    exact ⟨toIcoMod_mem_Ico hp a _, toIcoMod_mem_Ico hp b _⟩
  have hvec : v ∈ rgPeriodLattice T.basis := by
    dsimp [v]
    exact rgPeriodVector_mem T.basis _ _
  have hneg : -realHex v ∈ (rgPeriodLattice T.basis).map realHexHom := by
    apply AddSubgroup.mem_map.mpr
    refine ⟨-v, (rgPeriodLattice T.basis).neg_mem hvec, ?_⟩
    change realHexHom (-v) = -realHexHom v
    exact map_neg realHexHom v
  have hproj : rgTorusProjection T x' = z := by
    change QuotientAddGroup.mk x' = z
    calc
      QuotientAddGroup.mk x' = QuotientAddGroup.mk x := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        change x' - x ∈ (rgPeriodLattice T.basis).map realHexHom
        simpa [x', sub_eq_add_neg, realHex] using hneg
      _ = z := hx
  exact ⟨x', hmem, hproj⟩

/-- Every quotient honeycomb triangle has a representative whose triangle
center lies in the translated half-open period cell. The discrete period
translation is retained in the conclusion so edge-orbit lifts can be
constructed in one finite planar cell (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorus_exists_halfOpenVertexRepresentative (T : RGTorusShape)
    (a b : ℝ) (v : HexVertex) :
    ∃ w : HexVertex,
      triangleCenter w ∈ rgTorusHalfOpenCutCell T a b ∧
      quotientHex (rgPeriodLattice T.basis) w =
        quotientHex (rgPeriodLattice T.basis) v := by
  obtain ⟨x, hxcell, hxproj⟩ := rgTorus_exists_halfOpenCutRepresentative T a b
    (rgTorusProjection T (triangleCenter v))
  have hperiod : x - triangleCenter v ∈
      (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxproj
  obtain ⟨t, ht, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hreal : realHex t = x - triangleCenter v := by
    simpa [realHexHom] using hmap
  let w := translateHex t v
  have hcenter : triangleCenter w = x := by
    have htranslate : triangleCenter (translateHex t v) =
        triangleCenter v + realHex t := by
      rcases v with ⟨p, c⟩
      ext <;> simp [triangleCenter, latticePoint, translateHex, realHex] <;> ring_nf
    change triangleCenter (translateHex t v) = x
    rw [htranslate, hreal]
    abel
  refine ⟨w, ?_, ?_⟩
  · rw [hcenter]
    exact hxcell
  · dsimp [w]
    exact quotientHex_translate_period ht v

/-- The quotient projection is injective on the translated half-open cell. -/
theorem rgTorusProjection_injOn_halfOpenCutCell (T : RGTorusShape) (a b : ℝ) :
    Set.InjOn (rgTorusProjection T) (rgTorusHalfOpenCutCell T a b) := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨v, hv, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hvreal : realHex v = x - y := by
    simpa [realHexHom] using hmap
  obtain ⟨m, n, hcoords⟩ := rgPeriodCoordinates_integer T.basis v hv
  have hcoords' : torusCutCoordinates T.basis (x - y) = ((m : ℝ), (n : ℝ)) := by
    rw [← hvreal]
    exact hcoords
  have hdiff := torusCutCoordinates_sub T.basis x y
  have hcoorddiff : torusCutCoordinates T.basis x -
      torusCutCoordinates T.basis y = ((m : ℝ), (n : ℝ)) := by
    rw [← hdiff]
    exact hcoords'
  have hmEq := congrArg Prod.fst hcoorddiff
  have hnEq := congrArg Prod.snd hcoorddiff
  have hmEq' : (torusCutCoordinates T.basis x).1 -
      (torusCutCoordinates T.basis y).1 = (m : ℝ) := by simpa using hmEq
  have hnEq' : (torusCutCoordinates T.basis x).2 -
      (torusCutCoordinates T.basis y).2 = (n : ℝ) := by simpa using hnEq
  have hmBounds : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := by
    constructor
    · have hlow : -1 < (torusCutCoordinates T.basis x).1 -
        (torusCutCoordinates T.basis y).1 := by
        rcases hx with ⟨hx₁, hx₂⟩
        rcases hy with ⟨hy₁, hy₂⟩
        change a ≤ _ ∧ _ < a + 1 at hx₁
        change a ≤ _ ∧ _ < a + 1 at hy₁
        linarith
      rw [hmEq'] at hlow
      exact hlow
    · have hhigh : (torusCutCoordinates T.basis x).1 -
        (torusCutCoordinates T.basis y).1 < 1 := by
        rcases hx with ⟨hx₁, hx₂⟩
        rcases hy with ⟨hy₁, hy₂⟩
        change a ≤ _ ∧ _ < a + 1 at hx₁
        change a ≤ _ ∧ _ < a + 1 at hy₁
        linarith
      rw [hmEq'] at hhigh
      exact hhigh
  have hnBounds : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
    constructor
    · have hlow : -1 < (torusCutCoordinates T.basis x).2 -
        (torusCutCoordinates T.basis y).2 := by
        rcases hx with ⟨hx₁, hx₂⟩
        rcases hy with ⟨hy₁, hy₂⟩
        change b ≤ _ ∧ _ < b + 1 at hx₂
        change b ≤ _ ∧ _ < b + 1 at hy₂
        linarith
      rw [hnEq'] at hlow
      exact hlow
    · have hhigh : (torusCutCoordinates T.basis x).2 -
        (torusCutCoordinates T.basis y).2 < 1 := by
        rcases hx with ⟨hx₁, hx₂⟩
        rcases hy with ⟨hy₁, hy₂⟩
        change b ≤ _ ∧ _ < b + 1 at hx₂
        change b ≤ _ ∧ _ < b + 1 at hy₂
        linarith
      rw [hnEq'] at hhigh
      exact hhigh
  have hm : m = 0 := by
    have hmi : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast hmBounds
    omega
  have hn : n = 0 := by
    have hni : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hnBounds
    omega
  have hcoord : torusCutCoordinates T.basis x =
      torusCutCoordinates T.basis y := by
    apply Prod.ext
    · have h' := hmEq'
      rw [hm] at h'
      have h'' : (torusCutCoordinates T.basis x).1 -
          (torusCutCoordinates T.basis y).1 = 0 := by simpa using h'
      exact sub_eq_zero.mp h''
    · have h' := hnEq'
      rw [hn] at h'
      have h'' : (torusCutCoordinates T.basis x).2 -
          (torusCutCoordinates T.basis y).2 = 0 := by simpa using h'
      exact sub_eq_zero.mp h''
  have hxrec := torusCutCoordinates_reconstruct T.basis x
  have hyrec := torusCutCoordinates_reconstruct T.basis y
  rw [hcoord] at hxrec
  exact hxrec.symm.trans hyrec

/-- A translated open period cell contains at most one representative of
each quotient point. The proof uses the integer period coordinates and the
strict width-one bounds of the cell. -/
theorem rgTorusProjection_injOn_openCutCell (T : RGTorusShape) (a b : ℝ) :
    Set.InjOn (rgTorusProjection T) (rgTorusOpenCutCell T a b) := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨v, hv, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hvreal : realHex v = x - y := by
    simpa [realHexHom] using hmap
  obtain ⟨m, n, hcoords⟩ := rgPeriodCoordinates_integer T.basis v hv
  have hcoords' : torusCutCoordinates T.basis (x - y) = ((m : ℝ), (n : ℝ)) := by
    rw [← hvreal]
    exact hcoords
  have hdiff := torusCutCoordinates_sub T.basis x y
  have hcoorddiff : torusCutCoordinates T.basis x -
      torusCutCoordinates T.basis y = ((m : ℝ), (n : ℝ)) := by
    rw [← hdiff]
    exact hcoords'
  have hmEq := congrArg Prod.fst hcoorddiff
  have hnEq := congrArg Prod.snd hcoorddiff
  have hmEq' : (torusCutCoordinates T.basis x).1 -
      (torusCutCoordinates T.basis y).1 = (m : ℝ) := by simpa using hmEq
  have hnEq' : (torusCutCoordinates T.basis x).2 -
      (torusCutCoordinates T.basis y).2 = (n : ℝ) := by simpa using hnEq
  have hmBounds : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := by
    constructor
    · dsimp [rgTorusOpenCutCell] at hx hy
      have hlow : -1 < (torusCutCoordinates T.basis x).1 -
          (torusCutCoordinates T.basis y).1 := by
        linarith [hx.1, hx.2.1, hy.1, hy.2.1]
      rw [hmEq'] at hlow
      exact hlow
    · dsimp [rgTorusOpenCutCell] at hx hy
      have hhigh : (torusCutCoordinates T.basis x).1 -
          (torusCutCoordinates T.basis y).1 < 1 := by
        linarith [hx.1, hx.2.1, hy.1, hy.2.1]
      rw [hmEq'] at hhigh
      exact hhigh
  have hnBounds : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
    constructor
    · dsimp [rgTorusOpenCutCell] at hx hy
      have hlow : -1 < (torusCutCoordinates T.basis x).2 -
          (torusCutCoordinates T.basis y).2 := by
        linarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
      rw [hnEq'] at hlow
      exact hlow
    · dsimp [rgTorusOpenCutCell] at hx hy
      have hhigh : (torusCutCoordinates T.basis x).2 -
          (torusCutCoordinates T.basis y).2 < 1 := by
        linarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
      rw [hnEq'] at hhigh
      exact hhigh
  have hm : m = 0 := by
    have hmi : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast hmBounds
    omega
  have hn : n = 0 := by
    have hni : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hnBounds
    omega
  have hcoord : torusCutCoordinates T.basis x =
      torusCutCoordinates T.basis y := by
    apply Prod.ext
    · have h' := hmEq'
      rw [hm] at h'
      have h'' : (torusCutCoordinates T.basis x).1 -
          (torusCutCoordinates T.basis y).1 = 0 := by simpa using h'
      exact sub_eq_zero.mp h''
    · have h' := hnEq'
      rw [hn] at h'
      have h'' : (torusCutCoordinates T.basis x).2 -
          (torusCutCoordinates T.basis y).2 = 0 := by simpa using h'
      exact sub_eq_zero.mp h''
  have hxrec := torusCutCoordinates_reconstruct T.basis x
  have hyrec := torusCutCoordinates_reconstruct T.basis y
  rw [hcoord] at hxrec
  exact hxrec.symm.trans hyrec

/-- The global inverse chart chooses the unique representative in a
translated half-open period cell. -/
noncomputable def rgTorusHalfOpenCutLift (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) : DiagonalPoint :=
  Classical.choose (rgTorus_exists_halfOpenCutRepresentative T a b z)

/-- The half-open inverse chart maps every quotient point to its own class. -/
theorem rgTorusHalfOpenCutLift_projection (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) :
    rgTorusProjection T (rgTorusHalfOpenCutLift T a b z) = z :=
  (Classical.choose_spec (rgTorus_exists_halfOpenCutRepresentative T a b z)).2

/-- The global inverse chart takes values in the selected half-open cell. -/
theorem rgTorusHalfOpenCutLift_mem (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) :
    rgTorusHalfOpenCutLift T a b z ∈ rgTorusHalfOpenCutCell T a b :=
  (Classical.choose_spec (rgTorus_exists_halfOpenCutRepresentative T a b z)).1

/-- The half-open inverse chart is injective. -/
theorem rgTorusHalfOpenCutLift_injective (T : RGTorusShape) (a b : ℝ) :
    Function.Injective (rgTorusHalfOpenCutLift T a b) := by
  intro x y hxy
  calc
    x = rgTorusProjection T (rgTorusHalfOpenCutLift T a b x) :=
      (rgTorusHalfOpenCutLift_projection T a b x).symm
    _ = rgTorusProjection T (rgTorusHalfOpenCutLift T a b y) :=
      congrArg (rgTorusProjection T) hxy
    _ = y := rgTorusHalfOpenCutLift_projection T a b y

/-- The quotient classes on the translated boundary of the period cell.
The two coordinate equalities are taken in the unit circle, so the set is
independent of the chosen representative upstairs. -/
def rgTorusCutBoundaryClasses (T : RGTorusShape) (a b : ℝ) :
    Set (RGTorusPlane T) :=
  {z | ∃ x : DiagonalPoint, rgTorusProjection T x = z ∧
    (((torusCutCoordinates T.basis x).1 : UnitAddCircle) = (a : UnitAddCircle) ∨
      ((torusCutCoordinates T.basis x).2 : UnitAddCircle) = (b : UnitAddCircle))}

/-- Quotient classes with a representative in the existing cut boundary
neighborhood. -/
def rgTorusCutBoundaryNeighborhood (T : RGTorusShape) (τ : TorusCutPhase)
    (L : ℝ) : Set (RGTorusPlane T) :=
  {z | ∃ x : DiagonalPoint, rgTorusProjection T x = z ∧
    x ∈ torusCutBoundaryLayer T.basis τ L}

/-- Real representatives of the two circle coordinates of a translated
fundamental-parallelogram cut. -/
theorem rgTorusCutPhaseRealRepresentatives_exists (τ : TorusCutPhase) :
    ∃ p : ℝ × ℝ, (p.1 : UnitAddCircle) = τ.1 ∧
      (p.2 : UnitAddCircle) = τ.2 := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective τ.1
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective τ.2
  exact ⟨(a, b), by simpa using And.intro ha hb⟩

noncomputable def rgTorusCutPhaseRealRepresentatives (τ : TorusCutPhase) : ℝ × ℝ :=
  Classical.choose (rgTorusCutPhaseRealRepresentatives_exists τ)

/-- The chosen real coordinates represent the specified torus cut phase. -/
theorem rgTorusCutPhaseRealRepresentatives_spec (τ : TorusCutPhase) :
    ((rgTorusCutPhaseRealRepresentatives τ).1 : UnitAddCircle) = τ.1 ∧
      ((rgTorusCutPhaseRealRepresentatives τ).2 : UnitAddCircle) = τ.2 :=
  by
    simpa [rgTorusCutPhaseRealRepresentatives] using
      Classical.choose_spec (rgTorusCutPhaseRealRepresentatives_exists τ)

/-- The quotient torus with a specified translated cut neighborhood
removed. -/
def rgTorusCutDomainForPhase (T : RGTorusShape) (τ : TorusCutPhase)
    (L : ℝ) : Type :=
  {z : RGTorusPlane T // z ∉ rgTorusCutBoundaryNeighborhood T τ L}

/-- The torus with the translated boundary neighborhood removed. -/
def rgTorusCutOpenDomainAwayFromBoundary (T : RGTorusShape)
    (a b L : ℝ) : Type :=
  {z : RGTorusPlane T // z ∉ rgTorusCutBoundaryNeighborhood T
    ((a : UnitAddCircle), (b : UnitAddCircle)) L}

/-- Every point on a translated cut boundary lies in its nonnegative-width
boundary neighborhood. -/
theorem rgTorusCutBoundaryClasses_subset_neighborhood (T : RGTorusShape)
    (a b : ℝ) (L : ℝ) (hL : 0 ≤ L) :
    rgTorusCutBoundaryClasses T a b ⊆
      rgTorusCutBoundaryNeighborhood T
        ((a : UnitAddCircle), (b : UnitAddCircle)) L := by
  rintro z ⟨x, hx, hphase | hphase⟩
  · refine ⟨x, hx, ?_⟩
    refine ⟨x, ?_, ?_⟩
    · change ((torusCutCoordinates T.basis x).1 : UnitAddCircle) =
        (a : UnitAddCircle) ∨ _
      exact Or.inl hphase
    · simpa [periodDistance, triangularDistanceSq] using hL
  · refine ⟨x, hx, ?_⟩
    refine ⟨x, ?_, ?_⟩
    · change _ ∨ ((torusCutCoordinates T.basis x).2 : UnitAddCircle) =
        (b : UnitAddCircle)
      exact Or.inr hphase
    · simpa [periodDistance, triangularDistanceSq] using hL

/-- A canonical half-open representative that is not in the boundary
classes is strictly inside the translated open cell. -/
theorem rgTorusHalfOpenCutLift_mem_open_of_not_boundary (T : RGTorusShape)
    (a b : ℝ) (z : RGTorusPlane T)
    (hz : z ∉ rgTorusCutBoundaryClasses T a b) :
    rgTorusHalfOpenCutLift T a b z ∈ rgTorusOpenCutCell T a b := by
  let x := rgTorusHalfOpenCutLift T a b z
  have hx : x ∈ rgTorusHalfOpenCutCell T a b := by
    exact rgTorusHalfOpenCutLift_mem T a b z
  have hxproj : rgTorusProjection T x = z :=
    rgTorusHalfOpenCutLift_projection T a b z
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hx₁ with ⟨h₁lo, h₁hi⟩
  rcases hx₂ with ⟨h₂lo, h₂hi⟩
  have h₁ne : (torusCutCoordinates T.basis x).1 ≠ a := by
    intro hEq
    apply hz
    exact ⟨x, hxproj, Or.inl (congrArg (fun u : ℝ => (u : UnitAddCircle)) hEq)⟩
  have h₂ne : (torusCutCoordinates T.basis x).2 ≠ b := by
    intro hEq
    apply hz
    exact ⟨x, hxproj, Or.inr (congrArg (fun u : ℝ => (u : UnitAddCircle)) hEq)⟩
  have h₁lt : a < (torusCutCoordinates T.basis x).1 := by
    by_contra hn
    have heq : (torusCutCoordinates T.basis x).1 = a :=
      le_antisymm (le_of_not_gt hn) h₁lo
    exact h₁ne heq
  have h₂lt : b < (torusCutCoordinates T.basis x).2 := by
    by_contra hn
    have heq : (torusCutCoordinates T.basis x).2 = b :=
      le_antisymm (le_of_not_gt hn) h₂lo
    exact h₂ne heq
  exact ⟨h₁lt, h₁hi, h₂lt, h₂hi⟩

/-- Removing the translated cut neighborhood leaves points whose canonical
representatives lie in the open fundamental cell. This is the global
cut-open lift carrier of the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. -/
theorem rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood
    (T : RGTorusShape) (a b L : ℝ) (hL : 0 ≤ L) (z : RGTorusPlane T)
    (hz : z ∉ rgTorusCutBoundaryNeighborhood T
      ((a : UnitAddCircle), (b : UnitAddCircle)) L) :
    rgTorusHalfOpenCutLift T a b z ∈ rgTorusOpenCutCell T a b := by
  apply rgTorusHalfOpenCutLift_mem_open_of_not_boundary T a b z
  intro hboundary
  exact hz (rgTorusCutBoundaryClasses_subset_neighborhood T a b L hL hboundary)

/-- If a quotient point already has a representative in the open cut cell,
the global half-open inverse chart selects that representative. -/
theorem rgTorusHalfOpenCutLift_eq_of_openRepresentative
    (T : RGTorusShape) (a b : ℝ) (z : RGTorusPlane T)
    (x : DiagonalPoint) (hx : x ∈ rgTorusOpenCutCell T a b)
    (hproj : rgTorusProjection T x = z) :
    rgTorusHalfOpenCutLift T a b z = x := by
  apply rgTorusProjection_injOn_halfOpenCutCell T a b
    (rgTorusHalfOpenCutLift_mem T a b z)
  · rcases hx with ⟨ha, hb, hc, hd⟩
    exact ⟨⟨ha.le, hb⟩, ⟨hc.le, hd⟩⟩
  calc
    rgTorusProjection T (rgTorusHalfOpenCutLift T a b z) = z :=
      rgTorusHalfOpenCutLift_projection T a b z
    _ = rgTorusProjection T x := hproj.symm

/-- The cut-open lift map, defined on the quotient torus after deleting the
translated boundary neighborhood. -/
noncomputable def rgTorusCutOpenLiftOnCut (T : RGTorusShape) (a b L : ℝ)
    (z : rgTorusCutOpenDomainAwayFromBoundary T a b L) : DiagonalPoint :=
  rgTorusHalfOpenCutLift T a b z.1

/-- The cut-open lift of a point away from the boundary neighborhood lies in
the translated open fundamental cell. -/
theorem rgTorusCutOpenLiftOnCut_mem (T : RGTorusShape) (a b L : ℝ)
    (hL : 0 ≤ L) (z : rgTorusCutOpenDomainAwayFromBoundary T a b L) :
    rgTorusCutOpenLiftOnCut T a b L z ∈ rgTorusOpenCutCell T a b :=
  rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood T a b L hL z.1 z.2

/-- The cut-open lift is an inverse to quotient projection on its domain. -/
theorem rgTorusCutOpenLiftOnCut_projection (T : RGTorusShape) (a b L : ℝ)
    (z : rgTorusCutOpenDomainAwayFromBoundary T a b L) :
    rgTorusProjection T (rgTorusCutOpenLiftOnCut T a b L z) = z.1 :=
  rgTorusHalfOpenCutLift_projection T a b z.1

/-- The quotient projection has an injective inverse on the cut-open domain. -/
theorem rgTorusCutOpenLiftOnCut_injective (T : RGTorusShape) (a b L : ℝ) :
    Function.Injective (rgTorusCutOpenLiftOnCut T a b L) := by
  intro x y hxy
  apply Subtype.ext
  calc
    x.1 = rgTorusProjection T (rgTorusCutOpenLiftOnCut T a b L x) :=
      (rgTorusCutOpenLiftOnCut_projection T a b L x).symm
    _ = rgTorusProjection T (rgTorusCutOpenLiftOnCut T a b L y) :=
      congrArg (rgTorusProjection T) hxy
    _ = y.1 := rgTorusCutOpenLiftOnCut_projection T a b L y

/-- The source cut-open inverse chart for an arbitrary torus cut phase. -/
noncomputable def rgTorusCutOpenLiftForPhase (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ)
    (z : rgTorusCutDomainForPhase T τ L) : DiagonalPoint :=
  rgTorusHalfOpenCutLift T (rgTorusCutPhaseRealRepresentatives τ).1
    (rgTorusCutPhaseRealRepresentatives τ).2 z.1

/-- The source cut-open chart sends every point outside the chosen boundary
neighborhood into the open translated fundamental cell. -/
theorem rgTorusCutOpenLiftForPhase_mem (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L)
    (z : rgTorusCutDomainForPhase T τ L) :
    rgTorusCutOpenLiftForPhase T τ L z ∈
      rgTorusOpenCutCell T (rgTorusCutPhaseRealRepresentatives τ).1
        (rgTorusCutPhaseRealRepresentatives τ).2 := by
  have hphase := rgTorusCutPhaseRealRepresentatives_spec τ
  have hz : z.1 ∉ rgTorusCutBoundaryNeighborhood T
      (((rgTorusCutPhaseRealRepresentatives τ).1 : UnitAddCircle),
        ((rgTorusCutPhaseRealRepresentatives τ).2 : UnitAddCircle)) L := by
    simpa [hphase.1, hphase.2] using z.2
  exact rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood T
    (rgTorusCutPhaseRealRepresentatives τ).1
    (rgTorusCutPhaseRealRepresentatives τ).2 L hL z.1 hz

/-- The source cut-open inverse chart projects back to the original torus
point. -/
theorem rgTorusCutOpenLiftForPhase_projection (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ)
    (z : rgTorusCutDomainForPhase T τ L) :
    rgTorusProjection T (rgTorusCutOpenLiftForPhase T τ L z) = z.1 :=
  rgTorusHalfOpenCutLift_projection T _ _ z.1

/-- If a cut-domain point is already represented by a point in the selected
open cell, the cut-open inverse chart returns that representative. -/
theorem rgTorusCutOpenLiftForPhase_eq_of_openRepresentative
    (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ)
    (z : rgTorusCutDomainForPhase T τ L) (x : DiagonalPoint)
    (hx : x ∈ rgTorusOpenCutCell T
      (rgTorusCutPhaseRealRepresentatives τ).1
      (rgTorusCutPhaseRealRepresentatives τ).2)
    (hproj : rgTorusProjection T x = z.1) :
    rgTorusCutOpenLiftForPhase T τ L z = x := by
  unfold rgTorusCutOpenLiftForPhase
  exact rgTorusHalfOpenCutLift_eq_of_openRepresentative T _ _ z.1 x hx hproj

/-- The inverse chart for a translated cut is injective. -/
theorem rgTorusCutOpenLiftForPhase_injective (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ) :
    Function.Injective (rgTorusCutOpenLiftForPhase T τ L) := by
  intro x y hxy
  apply Subtype.ext
  calc
    x.1 = rgTorusProjection T (rgTorusCutOpenLiftForPhase T τ L x) :=
      (rgTorusCutOpenLiftForPhase_projection T τ L x).symm
    _ = rgTorusProjection T (rgTorusCutOpenLiftForPhase T τ L y) :=
      congrArg (rgTorusProjection T) hxy
    _ = y.1 := rgTorusCutOpenLiftForPhase_projection T τ L y

/-- If one representative of a quotient point is away from the periodic
cut strip, then every representative is away from it. This places retained
support vertices in the domain of the open-cell inverse chart. -/
theorem rgTorusProjection_not_mem_cutBoundaryNeighborhood_of_rep_not_boundaryLayer
    (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ) (x : DiagonalPoint)
    (hx : x ∉ torusCutBoundaryLayer T.basis τ L) :
    rgTorusProjection T x ∉ rgTorusCutBoundaryNeighborhood T τ L := by
  intro hbad
  obtain ⟨y, hproj, hy⟩ := hbad
  have hperiod : y - x ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hproj
  obtain ⟨p, hp, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hdiff : realHex p = y - x := by
    simpa [realHexHom] using hmap
  have hyEq : y = x + realHex p := by
    calc
      y = (y - x) + x := by abel
      _ = realHex p + x := by rw [hdiff]
      _ = x + realHex p := by abel
  have hiff := torusCutBoundaryLayer_add_period T.basis p hp x τ L
  have htranslate : x + realHex p ∈ torusCutBoundaryLayer T.basis τ L := by
    simpa [hyEq] using hy
  exact hx (hiff.mp htranslate)

/-- Every quotient support vertex outside the translated boundary cut has
a planar representative in the open fundamental cell. This is the point
lift of the discrete support restriction in the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. -/
theorem rgTorusCutOpenLift_supportVertex_exists
    (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L)
    (v : QuotientHexVertex (rgPeriodLattice T.basis))
    (hv : torusCutVertexLift T v ∉ torusCutBoundaryLayer T.basis τ L) :
    ∃ x : DiagonalPoint,
      x ∈ rgTorusOpenCutCell T
        (rgTorusCutPhaseRealRepresentatives τ).1
        (rgTorusCutPhaseRealRepresentatives τ).2 ∧
      rgTorusProjection T x =
        rgTorusProjection T (torusCutVertexLift T v) := by
  let z : rgTorusCutDomainForPhase T τ L :=
    ⟨rgTorusProjection T (torusCutVertexLift T v),
      rgTorusProjection_not_mem_cutBoundaryNeighborhood_of_rep_not_boundaryLayer T τ L
        (torusCutVertexLift T v) hv⟩
  refine ⟨rgTorusCutOpenLiftForPhase T τ L z, ?_, ?_⟩
  · exact rgTorusCutOpenLiftForPhase_mem T τ L hL z
  · exact rgTorusCutOpenLiftForPhase_projection T τ L z

/-- The inverse of the quotient projection restricted to the translated
open fundamental cell. -/
noncomputable def rgTorusCutOpenLift (T : RGTorusShape) (a b : ℝ)
    (z : rgTorusCutOpenDomain T a b) : DiagonalPoint :=
  Classical.choose z.property

/-- The inverse chart projects back to its quotient point. -/
theorem rgTorusCutOpenLift_projection (T : RGTorusShape) (a b : ℝ)
    (z : rgTorusCutOpenDomain T a b) :
    rgTorusProjection T (rgTorusCutOpenLift T a b z) = z.1 :=
  (Classical.choose_spec z.property).2

/-- The inverse chart takes values in the chosen open period cell. -/
theorem rgTorusCutOpenLift_mem (T : RGTorusShape) (a b : ℝ)
    (z : rgTorusCutOpenDomain T a b) :
    rgTorusCutOpenLift T a b z ∈ rgTorusOpenCutCell T a b :=
  (Classical.choose_spec z.property).1

/-- The inverse chart is injective because the quotient projection is
injective on the open fundamental cell. -/
theorem rgTorusCutOpenLift_injective (T : RGTorusShape) (a b : ℝ) :
    Function.Injective (rgTorusCutOpenLift T a b) := by
  intro x y hxy
  apply Subtype.ext
  calc
    x.1 = rgTorusProjection T (rgTorusCutOpenLift T a b x) :=
      (rgTorusCutOpenLift_projection T a b x).symm
    _ = rgTorusProjection T (rgTorusCutOpenLift T a b y) :=
      congrArg (rgTorusProjection T) hxy
    _ = y.1 := rgTorusCutOpenLift_projection T a b y

end TiltedIsing.Impl.RG

end

/-!
## Statements

### `rgTorusProjection_injOn_openCutCell`

Lean statement, verbatim:

```lean
theorem rgTorusProjection_injOn_openCutCell (T : RGTorusShape) (a b : ℝ) :
    Set.InjOn (rgTorusProjection T) (rgTorusOpenCutCell T a b)
```

* Torus and translated cut coordinates: `T`, `a`, and `b`.
* Open fundamental-cell restriction: `rgTorusOpenCutCell T a b`.
* Injectivity of the quotient projection: the conclusion, proved from integer period coordinates and width-one strict inequalities.

### `rgTorusCutOpenLift_projection`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLift_projection (T : RGTorusShape) (a b : ℝ)
    (z : rgTorusCutOpenDomain T a b) :
    rgTorusProjection T (rgTorusCutOpenLift T a b z) = z.1
```

* Quotient point in the cut-open domain: `z : rgTorusCutOpenDomain T a b`.
* Inverse map: `rgTorusCutOpenLift T a b z`.
* Inverse law: the projected lift is exactly `z.1`.

### `rgTorusCutOpenLift_injective`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLift_injective (T : RGTorusShape) (a b : ℝ) :
    Function.Injective (rgTorusCutOpenLift T a b)
```

* Cut-open quotient domain: `T`, `a`, and `b`.
* Injectivity of its inverse chart: the conclusion.

These chart declarations are carrier infrastructure for the cut-open lift
in the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; they do not assert planar fatness of the lifted
support.

### `rgTorus_exists_halfOpenCutRepresentative`

Lean statement, verbatim:

```lean
theorem rgTorus_exists_halfOpenCutRepresentative (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) :
    ∃ x : DiagonalPoint, x ∈ rgTorusHalfOpenCutCell T a b ∧
      rgTorusProjection T x = z
```

* Quotient torus and translated cell: `T`, `a`, and `b`.
* Quotient point: `z`.
* Selected covering-plane representative and cell membership: `x` and the first conjunct.
* Projection identity: the final conjunct.

### `rgTorusProjection_injOn_halfOpenCutCell`

Lean statement, verbatim:

```lean
theorem rgTorusProjection_injOn_halfOpenCutCell (T : RGTorusShape) (a b : ℝ) :
    Set.InjOn (rgTorusProjection T) (rgTorusHalfOpenCutCell T a b)
```

* Torus and translated cell: `T`, `a`, and `b`.
* Half-open representative convention: `rgTorusHalfOpenCutCell T a b`.
* Unique quotient representative: the conclusion.

### `rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood`

Lean statement, verbatim:

```lean
theorem rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood
    (T : RGTorusShape) (a b L : ℝ) (hL : 0 ≤ L) (z : RGTorusPlane T)
    (hz : z ∉ rgTorusCutBoundaryNeighborhood T
      ((a : UnitAddCircle), (b : UnitAddCircle)) L) :
    rgTorusHalfOpenCutLift T a b z ∈ rgTorusOpenCutCell T a b
```

* Torus, translated boundary coordinates, and strip width: `T`, `a`, `b`, `L`, and `hL`.
* Quotient point away from the cut neighborhood: `z` and `hz`.
* Lift lies strictly inside the open period cell: the conclusion.

### `rgTorusHalfOpenCutLift_eq_of_openRepresentative`

Lean statement, verbatim:

```lean
theorem rgTorusHalfOpenCutLift_eq_of_openRepresentative
    (T : RGTorusShape) (a b : ℝ) (z : RGTorusPlane T)
    (x : DiagonalPoint) (hx : x ∈ rgTorusOpenCutCell T a b)
    (hproj : rgTorusProjection T x = z) :
    rgTorusHalfOpenCutLift T a b z = x
```

* Torus, translated cell, and quotient point: `T`, `a`, `b`, and `z`.
* A planar representative in the open cell: `x` and `hx`.
* Its projection identity: `hproj`.
* Agreement with the canonical half-open chart: the conclusion.

### `rgTorusCutOpenLiftOnCut_injective`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftOnCut_injective (T : RGTorusShape) (a b L : ℝ) :
    Function.Injective (rgTorusCutOpenLiftOnCut T a b L)
```

* Torus and translated cut with its boundary width: `T`, `a`, `b`, and `L`.
* Cut-open domain: `rgTorusCutOpenDomainAwayFromBoundary T a b L`.
* Injectivity of the inverse quotient chart: the conclusion.

### `rgTorusCutOpenLiftForPhase_injective`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftForPhase_injective (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ) :
    Function.Injective (rgTorusCutOpenLiftForPhase T τ L)
```

* Torus and selected cut phase: `T` and `τ`.
* Boundary-neighborhood width: `L`.
* Quotient domain outside that neighborhood: `rgTorusCutDomainForPhase T τ L`.
* Injectivity of the translated cut-open inverse chart: the conclusion.

### `rgTorusCutOpenLiftForPhase_eq_of_openRepresentative`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftForPhase_eq_of_openRepresentative
    (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ)
    (z : rgTorusCutDomainForPhase T τ L) (x : DiagonalPoint)
    (hx : x ∈ rgTorusOpenCutCell T
      (rgTorusCutPhaseRealRepresentatives τ).1
      (rgTorusCutPhaseRealRepresentatives τ).2)
    (hproj : rgTorusProjection T x = z.1) :
    rgTorusCutOpenLiftForPhase T τ L z = x
```

* Torus and translated cut: `T`, `τ`, and `L`.
* Quotient point outside the cut neighborhood: `z`.
* Representative in the open period cell: `x` and `hx`.
* Projection identity: `hproj`.
* Chart selects the given representative: the conclusion.

### `rgTorusHalfOpenCutLift_projection`

Lean statement, verbatim:

```lean
theorem rgTorusHalfOpenCutLift_projection (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) :
    rgTorusProjection T (rgTorusHalfOpenCutLift T a b z) = z
```

* Torus, translated cell, and quotient point: `T`, `a`, `b`, and `z`.
* Projection inverse law: the conclusion.

### `rgTorusHalfOpenCutLift_mem`

Lean statement, verbatim:

```lean
theorem rgTorusHalfOpenCutLift_mem (T : RGTorusShape) (a b : ℝ)
    (z : RGTorusPlane T) :
    rgTorusHalfOpenCutLift T a b z ∈ rgTorusHalfOpenCutCell T a b
```

* Torus, translated cell, and quotient point: `T`, `a`, `b`, and `z`.
* Half-open representative membership: the conclusion.

### `rgTorusHalfOpenCutLift_injective`

Lean statement, verbatim:

```lean
theorem rgTorusHalfOpenCutLift_injective (T : RGTorusShape) (a b : ℝ) :
    Function.Injective (rgTorusHalfOpenCutLift T a b)
```

* Torus and translated cell: `T`, `a`, and `b`.
* Injectivity of the global half-open inverse chart: the conclusion.

### `rgTorusCutPhaseRealRepresentatives_exists`

Lean statement, verbatim:

```lean
theorem rgTorusCutPhaseRealRepresentatives_exists (τ : TorusCutPhase) :
    ∃ p : ℝ × ℝ, (p.1 : UnitAddCircle) = τ.1 ∧
      (p.2 : UnitAddCircle) = τ.2
```

* Translated cut phase: `τ`.
* Real lifts of its two circle coordinates: the existential conclusion.

### `rgTorusCutPhaseRealRepresentatives_spec`

Lean statement, verbatim:

```lean
theorem rgTorusCutPhaseRealRepresentatives_spec (τ : TorusCutPhase) :
    ((rgTorusCutPhaseRealRepresentatives τ).1 : UnitAddCircle) = τ.1 ∧
      ((rgTorusCutPhaseRealRepresentatives τ).2 : UnitAddCircle) = τ.2
```

* Selected translated cut phase: `τ`.
* Both chosen real coordinates represent its circle coordinates: the two conjuncts.

### `rgTorusCutBoundaryClasses_subset_neighborhood`

Lean statement, verbatim:

```lean
theorem rgTorusCutBoundaryClasses_subset_neighborhood (T : RGTorusShape)
    (a b : ℝ) (L : ℝ) (hL : 0 ≤ L) :
    rgTorusCutBoundaryClasses T a b ⊆
      rgTorusCutBoundaryNeighborhood T
        ((a : UnitAddCircle), (b : UnitAddCircle)) L
```

* Torus and translated boundary coordinates: `T`, `a`, and `b`.
* Nonnegative boundary width: `L` and `hL`.
* Boundary classes lie in the boundary neighborhood: the subset conclusion.

### `rgTorusHalfOpenCutLift_mem_open_of_not_boundary`

Lean statement, verbatim:

```lean
theorem rgTorusHalfOpenCutLift_mem_open_of_not_boundary (T : RGTorusShape)
    (a b : ℝ) (z : RGTorusPlane T)
    (hz : z ∉ rgTorusCutBoundaryClasses T a b) :
    rgTorusHalfOpenCutLift T a b z ∈ rgTorusOpenCutCell T a b
```

* Torus, cut, and quotient point: `T`, `a`, `b`, and `z`.
* Exclusion from the boundary classes: `hz`.
* Strict open-cell membership of the selected representative: the conclusion.

### `rgTorusCutOpenLiftOnCut_mem`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftOnCut_mem (T : RGTorusShape) (a b L : ℝ)
    (hL : 0 ≤ L) (z : rgTorusCutOpenDomainAwayFromBoundary T a b L) :
    rgTorusCutOpenLiftOnCut T a b L z ∈ rgTorusOpenCutCell T a b
```

* Torus, translated cut, and width: `T`, `a`, `b`, and `L`.
* Width sign and cut-domain point: `hL` and `z`.
* The selected lift lies in the open cell: the conclusion.

### `rgTorusCutOpenLiftOnCut_projection`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftOnCut_projection (T : RGTorusShape) (a b L : ℝ)
    (z : rgTorusCutOpenDomainAwayFromBoundary T a b L) :
    rgTorusProjection T (rgTorusCutOpenLiftOnCut T a b L z) = z.1
```

* Torus, cut, and cut-domain point: `T`, `a`, `b`, `L`, and `z`.
* Projection inverse law: the conclusion.

### `rgTorusCutOpenLiftForPhase_mem`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftForPhase_mem (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L)
    (z : rgTorusCutDomainForPhase T τ L) :
    rgTorusCutOpenLiftForPhase T τ L z ∈
      rgTorusOpenCutCell T (rgTorusCutPhaseRealRepresentatives τ).1
        (rgTorusCutPhaseRealRepresentatives τ).2
```

* Torus, cut phase, and strip width: `T`, `τ`, and `L`.
* Width sign and domain point: `hL` and `z`.
* Strict membership in the translated open cell: the conclusion.

### `rgTorusCutOpenLiftForPhase_projection`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLiftForPhase_projection (T : RGTorusShape)
    (τ : TorusCutPhase) (L : ℝ)
    (z : rgTorusCutDomainForPhase T τ L) :
    rgTorusProjection T (rgTorusCutOpenLiftForPhase T τ L z) = z.1
```

* Torus, cut phase, and domain point: `T`, `τ`, `L`, and `z`.
* Projection inverse law: the conclusion.

### `rgTorusCutOpenLift_mem`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLift_mem (T : RGTorusShape) (a b : ℝ)
    (z : rgTorusCutOpenDomain T a b) :
    rgTorusCutOpenLift T a b z ∈ rgTorusOpenCutCell T a b
```

* Torus, translated cut, and quotient point in the open-cell image: `T`, `a`, `b`, and `z`.
* The selected inverse lift lies in the open cell: the conclusion.

### `rgTorusProjection_not_mem_cutBoundaryNeighborhood_of_rep_not_boundaryLayer`

Lean statement, verbatim:

```lean
theorem rgTorusProjection_not_mem_cutBoundaryNeighborhood_of_rep_not_boundaryLayer
    (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ) (x : DiagonalPoint)
    (hx : x ∉ torusCutBoundaryLayer T.basis τ L) :
    rgTorusProjection T x ∉ rgTorusCutBoundaryNeighborhood T τ L
```

* Torus, cut phase, strip width, and representative: `T`, `τ`, `L`, and `x`.
* The representative avoids the periodic boundary layer: `hx`.
* No representative of its quotient class meets the cut neighborhood: the conclusion, by period invariance of the boundary layer.

### `rgTorusCutOpenLift_supportVertex_exists`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenLift_supportVertex_exists
    (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L)
    (v : QuotientHexVertex (rgPeriodLattice T.basis))
    (hv : torusCutVertexLift T v ∉ torusCutBoundaryLayer T.basis τ L) :
    ∃ x : DiagonalPoint,
      x ∈ rgTorusOpenCutCell T
        (rgTorusCutPhaseRealRepresentatives τ).1
        (rgTorusCutPhaseRealRepresentatives τ).2 ∧
      rgTorusProjection T x =
        rgTorusProjection T (torusCutVertexLift T v)
```

* Torus, selected cut, and nonnegative strip width: `T`, `τ`, `L`, and `hL`.
* Retained quotient support vertex: `v` and its exclusion from the boundary layer `hv`.
* A representative of its triangle-center class lies in the translated open cell: the existential `x` and first conjunct.
* Its quotient class is unchanged: the final projection equality.
-/

/-!
### `rgTorus_exists_halfOpenVertexRepresentative`

Lean statement, verbatim:

```lean
theorem rgTorus_exists_halfOpenVertexRepresentative (T : RGTorusShape)
    (a b : ℝ) (v : HexVertex) :
    ∃ w : HexVertex,
      triangleCenter w ∈ rgTorusHalfOpenCutCell T a b ∧
      quotientHex (rgPeriodLattice T.basis) w =
        quotientHex (rgPeriodLattice T.basis) v
```

* Torus and translated fundamental cell: `T`, `a`, and `b`.
* Input quotient vertex representative: `v`.
* Chosen planar representative: `w`; the first conjunct places its triangle center in the half-open cell.
* Quotient class preservation: the second conjunct.
* Source mapping: the finite representative selection used for the cut-open planar edge lift, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/
