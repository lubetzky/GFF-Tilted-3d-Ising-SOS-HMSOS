-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Footprint
public import TiltedIsing.Impl.Lozenge.TorusLift
public import TiltedIsing.Impl.Lozenge.TorusLocality
public import TiltedIsing.Impl.Tetris.PolymerFactorization
public import TiltedIsing.Impl.Sos.TwoStepHistory

import Mathlib.Tactic

/-!
# Planar confinement of an inserted outer family

The plane assertion of `lem:sos-small-locality#outer-confinement`,
Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`].  The reference tiling is represented by
its monotone stepped surface, a finite patch by its finite set of surface plaquettes, and each
outer state by the plane one-step modification in the sorting coordinates of `Footprint.lean`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- A finite connected patch in the lozenge tiling of an ended monotone reference surface
(Lemma 4.13 [`lem:sos-small-locality`]). The reference tiling data are carried with its patch;
a face in `faces` denotes its projected lozenge via `surfacePlaquetteEdge`. -/
structure PlanarSurfacePattern (φ : Cube → Bool) where
  referenceMonotone : Monotone3 φ
  referenceFiberEnds : ∀ i : Fin 3, HasFiberEnds i φ
  faces : Finset (SurfacePlaquette φ)
  nonempty : faces.Nonempty
  connected : PlaquettePatchConnected (faces : Set (SurfacePlaquette φ))

/-- A canonical ended plane surface used to witness that the patch-connectedness
predicate admits patches with more than one face. -/
def outerConfinementPlane : Cube → Bool :=
  fun c => decide (c.1 + c.2.1 + c.2.2 < 0)

private theorem outerConfinementPlane_monotone : Monotone3 outerConfinementPlane := by
  intro c i hc
  have hsum : c.1 + c.2.1 + c.2.2 < 0 := of_decide_eq_true hc
  have hcoord :
      (c - TiltedIsing.unitVec i).1 +
          (c - TiltedIsing.unitVec i).2.1 +
          (c - TiltedIsing.unitVec i).2.2 = c.1 + c.2.1 + c.2.2 - 1 := by
    fin_cases i <;> simp [TiltedIsing.unitVec] <;> ring
  have hprev :
      (c - TiltedIsing.unitVec i).1 +
          (c - TiltedIsing.unitVec i).2.1 +
          (c - TiltedIsing.unitVec i).2.2 < 0 := by rw [hcoord]; omega
  exact decide_eq_true_eq.mpr hprev

private theorem outerConfinementPlane_fiberEnds (i : Fin 3) :
    HasFiberEnds i outerConfinementPlane := by
  intro c
  fin_cases i
  · refine ⟨⟨-(c.2.1 + c.2.2), ?_⟩, ⟨-(c.2.1 + c.2.2), ?_⟩⟩
    · intro z hz
      change decide (z + c.2.1 + c.2.2 < 0) = true
      exact decide_eq_true_eq.mpr (by omega)
    · intro z hz
      change decide (z + c.2.1 + c.2.2 < 0) = false
      exact decide_eq_false_iff_not.mpr (by omega)
  · refine ⟨⟨-(c.1 + c.2.2), ?_⟩, ⟨-(c.1 + c.2.2), ?_⟩⟩
    · intro z hz
      change decide (c.1 + z + c.2.2 < 0) = true
      exact decide_eq_true_eq.mpr (by omega)
    · intro z hz
      change decide (c.1 + z + c.2.2 < 0) = false
      exact decide_eq_false_iff_not.mpr (by omega)
  · refine ⟨⟨-(c.1 + c.2.1), ?_⟩, ⟨-(c.1 + c.2.1), ?_⟩⟩
    · intro z hz
      change decide (c.1 + c.2.1 + z < 0) = true
      exact decide_eq_true_eq.mpr (by omega)
    · intro z hz
      change decide (c.1 + c.2.1 + z < 0) = false
      exact decide_eq_false_iff_not.mpr (by omega)

/-- The outer-confinement pattern carrier has a concrete connected patch with two distinct
surface faces, so the corrected hypothesis is nonvacuous. -/
theorem exists_planarSurfacePattern_with_two_faces :
    ∃ P : PlanarSurfacePattern outerConfinementPlane, 2 ≤ P.faces.card := by
  classical
  let c : Cube := (-1, 0, 0)
  have hface0 : IsSurfacePlaquette outerConfinementPlane c 0 := by
    change outerConfinementPlane c = true ∧
      outerConfinementPlane (c + TiltedIsing.unitVec 0) = false
    norm_num [outerConfinementPlane, c, TiltedIsing.unitVec]
  have hface1 : IsSurfacePlaquette outerConfinementPlane c 1 := by
    change outerConfinementPlane c = true ∧
      outerConfinementPlane (c + TiltedIsing.unitVec 1) = false
    norm_num [outerConfinementPlane, c, TiltedIsing.unitVec]
  let q0 : SurfacePlaquette outerConfinementPlane := ⟨(c, 0), hface0⟩
  let q1 : SurfacePlaquette outerConfinementPlane := ⟨(c, 1), hface1⟩
  have hne : q0 ≠ q1 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun q : SurfacePlaquette outerConfinementPlane => q.1.2) h)
  have hadj : TiltedIsing.PlaquetteAdj q0.1 q1.1 := by
    refine ⟨?_, c, 0, 1, by decide, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    exact fun h => hne (Subtype.ext h)
  have hadjSymm : TiltedIsing.PlaquetteAdj q1.1 q0.1 := by
    rcases hadj with ⟨hne', base, i, j, hij, hfirst, hsecond⟩
    exact ⟨hne'.symm, base, i, j, hij, hsecond, hfirst⟩
  let F : Finset (SurfacePlaquette outerConfinementPlane) := insert q0 {q1}
  have hconnected : PlaquettePatchConnected (F : Set (SurfacePlaquette outerConfinementPlane)) := by
    intro q r hq hr
    have hq' : q = q0 ∨ q = q1 := by simpa [F] using hq
    have hr' : r = q0 ∨ r = q1 := by simpa [F] using hr
    rcases hq' with hq' | hq' <;> rcases hr' with hr' | hr' <;> subst q <;> subst r
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by simp [F], by simp [F], hadj⟩
    · exact Relation.ReflTransGen.single ⟨by simp [F], by simp [F], hadjSymm⟩
    · exact Relation.ReflTransGen.refl
  have hcard : 2 ≤ F.card := by simp [F, hne]
  refine ⟨⟨outerConfinementPlane_monotone, outerConfinementPlane_fiberEnds, F, ?_, hconnected⟩, ?_⟩
  · simp [F]
  · simpa [F] using hcard

/-- One compatible outer state in the `x₁` inverse fiber over the reference height.  The
coordinates are relabeled as in `t1SortingRelabel`: the defect plane is the pair `(x₂,x₃)`,
while the sorting fibers run in the third coordinate (Definition 3.1 [`def:footprint`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
structure PlanarOuterModification (h : Square → ℤ) where
  support : Finset Square
  state : Cube → Bool
  modification : IsPlaneModification state h support
  supportConnected : SqStarConnected (support : Set Square)
  monotoneX₂ : AntitoneIn 0 state
  monotoneX₃ : AntitoneIn 1 state

/-- The compatibility condition for an unordered finite family of outer states: distinct
supports are disjoint and non-`*`-adjacent (Lemma 4.13 [`lem:sos-small-locality`]). -/
def PlanarOuterFamilySeparated {h : Square → ℤ}
    (A : Finset (PlanarOuterModification h)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a.support, ∀ y ∈ b.support,
    ¬ (x = y ∨ SqStarAdj x y)

/-- Enumerate an unordered outer family only for the finite patch-combination operation. -/
noncomputable def planarOuterFamilyEnumeration {h : Square → ℤ}
    (A : Finset (PlanarOuterModification h)) : Fin A.card ≃ A :=
  by simpa using (Fintype.equivFin A).symm

/-- The intermediate configuration produced by an unordered compatible family. -/
noncomputable def planarOuterIntermediate (h : Square → ℤ)
    (A : Finset (PlanarOuterModification h)) : Cube → Bool :=
  let E := planarOuterFamilyEnumeration A
  combinePatches h (fun i => (E i).val.support) (fun i => (E i).val.state)

/-- The cube-coordinate bounding box of the lifted faces of a finite surface pattern, enlarged
coordinatewise by a lattice distance.  This is the integer-coordinate form of the box in
Lemma 4.13 [`lem:sos-small-locality`]. -/
def planarPatternCoordinateValues {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (i : Fin 3) : Finset ℤ :=
  (P.faces.image (fun q => q.1.1)).image (fun x => cubeCoord x i)

def planarPatternCoordinateMin {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (i : Fin 3) : ℤ :=
  (planarPatternCoordinateValues P i).min'
    (Finset.image_nonempty.mpr (Finset.image_nonempty.mpr P.nonempty))

def planarPatternCoordinateMax {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (i : Fin 3) : ℤ :=
  (planarPatternCoordinateValues P i).max'
    (Finset.image_nonempty.mpr (Finset.image_nonempty.mpr P.nonempty))

def InEnlargedPlanarPatternBox {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (r : ℤ) (c : Cube) : Prop :=
  ∀ i : Fin 3,
    planarPatternCoordinateMin P i - r ≤ cubeCoord c i ∧
      cubeCoord c i ≤ planarPatternCoordinateMax P i + r

/-- Coordinate sup-distance between two lifted cubes. -/
def planarCubeLiftDistance (a b : Cube) : ℕ :=
  max (Int.natAbs (a.1 - b.1))
    (max (Int.natAbs (a.2.1 - b.2.1)) (Int.natAbs (a.2.2 - b.2.2)))

/-- The center of the unit cube face represented by a surface plaquette. -/
noncomputable def planarPlaquetteFaceCenter {φ : Cube → Bool} (q : SurfacePlaquette φ) : Fin 3 → ℝ :=
  fun k => (cubeCoord q.1.1 k : ℝ) + if k = q.1.2 then 1/2 else 0

/-- The source planar diameter of a patch, measured between the diagonal-plane centers of
its lifted lozenges (Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
noncomputable def planarPatternDiagonalDiameter {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) : ℝ :=
  max 0 ((P.faces.product P.faces).sup' (by
    obtain ⟨q,hq⟩ := P.nonempty
    exact ⟨(q,q), Finset.mem_product.mpr ⟨hq,hq⟩⟩) fun qr =>
    periodDistance true
      (diagonalCoordinates (planarPlaquetteFaceCenter qr.1))
      (diagonalCoordinates (planarPlaquetteFaceCenter qr.2)))

/-- An integer coordinate-diameter bound induced from the source planar diameter by the stepped
surface Lipschitz estimate. The extra unit accounts for cube centers versus face centers. -/
noncomputable def planarPatternLiftDiameter {φ : Cube → Bool} (P : PlanarSurfacePattern φ) : ℕ :=
  Nat.ceil (15 * planarPatternDiagonalDiameter P + 1)

/-- The face patch after applying the outer modifications: retained reference faces of `P` and
all new faces of the resulting intermediate surface. -/
def planarOuterPatternUpdate {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (H : Cube → Bool) : Set Cube :=
  {c | (∃ q ∈ P.faces, q.1.1 = c ∧ IsSurfacePlaquette H c q.1.2) ∨
    ∃ i : Fin 3, IsSurfacePlaquette H c i ∧ ¬ IsSurfacePlaquette φ c i}

/-- Sup-distance diameter bound for the lifted updated patch. -/
def PlanarOuterPatternDiameterBound {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (H : Cube → Bool) : Prop :=
  ∀ c ∈ planarOuterPatternUpdate P H, ∀ d ∈ planarOuterPatternUpdate P H,
    (planarCubeLiftDistance c d : ℝ) ≤ 100 * (1 + planarPatternDiagonalDiameter P)

private theorem planarMonotone3_antitoneIn (φ : Cube → Bool) (hφ : Monotone3 φ)
    (i : Fin 3) : AntitoneIn i φ := by
  intro c
  by_cases hc : φ (stepCube c i) = true
  · have hlower := hφ (stepCube c i) i hc
    have heq : stepCube c i - TiltedIsing.unitVec i = c := by
      fin_cases i <;> ext <;>
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] <;> omega
    rw [heq] at hlower
    simpa [hc, hlower]
  · have hn : φ (stepCube c i) = false := Bool.eq_false_iff.mpr hc
    simp [hn]

private theorem planarMonotone3_graph (φ : Cube → Bool) (hφ : Monotone3 φ)
    (hends : ∀ i : Fin 3, HasFiberEnds i φ) : IsGraphConfiguration φ := by
  intro x z
  let ω := fiber 2 φ (x.1, x.2, 0)
  have hω : HasEnds ω := hends 2 (x.1, x.2, 0)
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hs := planarMonotone3_antitoneIn φ hφ 2 (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hs)
  have heq : ω = sorted ω := sorted_unique ω hω ω hω hanti rfl
  have hcol : charge ω = TiltedIsing.columnHeight φ x := by
    simpa [ω, fiber, setCubeCoord, column] using charge_column_eq_columnHeight φ x
  have hv := congrFun heq z
  simpa [ω, fiber, setCubeCoord, sorted, hcol, IsGraphConfiguration] using hv

private theorem planarOuterIndexSeparated {h : Square → ℤ}
    (A : Finset (PlanarOuterModification h)) (hA : PlanarOuterFamilySeparated A) :
    PairwiseSeparatedSupports (fun i : Fin A.card =>
      (planarOuterFamilyEnumeration A i).val.support) := by
  intro i j hij x hx y hy hcontact
  let a := planarOuterFamilyEnumeration A i
  let b := planarOuterFamilyEnumeration A j
  have hab : a ≠ b := by
    intro he
    apply hij
    exact (planarOuterFamilyEnumeration A).injective he
  have habval : a.val ≠ b.val := by
    intro he
    exact hab (Subtype.ext he)
  exact hA a.val a.property b.val b.property habval x hx y hy hcontact

private theorem planarPatternMin_le {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (q : SurfacePlaquette φ) (hq : q ∈ P.faces) (i : Fin 3) :
    planarPatternCoordinateMin P i ≤ cubeCoord q.1.1 i := by
  unfold planarPatternCoordinateMin planarPatternCoordinateValues
  apply Finset.min'_le
  apply Finset.mem_image.mpr
  refine ⟨q.1.1, Finset.mem_image.mpr ?_, rfl⟩
  exact ⟨q, hq, rfl⟩

private theorem planarPattern_le_max {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (q : SurfacePlaquette φ) (hq : q ∈ P.faces) (i : Fin 3) :
    cubeCoord q.1.1 i ≤ planarPatternCoordinateMax P i := by
  unfold planarPatternCoordinateMax planarPatternCoordinateValues
  apply Finset.le_max'
  apply Finset.mem_image.mpr
  refine ⟨q.1.1, Finset.mem_image.mpr ?_, rfl⟩
  exact ⟨q, hq, rfl⟩

private theorem planarPlaquetteFaceCenter_onFace {φ : Cube → Bool}
    (q : SurfacePlaquette φ) :
    OnCubeFace q.1.1 q.1.2 (planarPlaquetteFaceCenter q) := by
  constructor
  · simp [planarPlaquetteFaceCenter]
  · intro k hki
    simp [planarPlaquetteFaceCenter, hki]

private theorem planarPlaquetteFaceCenter_onSurface {φ : Cube → Bool}
    (q : SurfacePlaquette φ) :
    OnSteppedSurface φ (planarPlaquetteFaceCenter q) :=
  ⟨q.1.1, q.1.2, q.2, planarPlaquetteFaceCenter_onFace q⟩

private theorem planarPlaquetteDistance_le_patternDiameter {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) (q r : SurfacePlaquette φ)
    (hq : q ∈ P.faces) (hr : r ∈ P.faces) :
    periodDistance true
      (diagonalCoordinates (planarPlaquetteFaceCenter q))
      (diagonalCoordinates (planarPlaquetteFaceCenter r)) ≤
        planarPatternDiagonalDiameter P := by
  have hmem : (q,r) ∈ P.faces.product P.faces := Finset.mem_product.mpr ⟨hq,hr⟩
  have hsup := Finset.le_sup'
    (f := fun qr => periodDistance true
      (diagonalCoordinates (planarPlaquetteFaceCenter qr.1))
      (diagonalCoordinates (planarPlaquetteFaceCenter qr.2))) hmem
  change _ ≤ max 0 _
  exact hsup.trans (le_max_right _ _)

private theorem planarCubeLiftDistance_le_faceCenterDistance {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) (q r : SurfacePlaquette φ) :
    (planarCubeLiftDistance q.1.1 r.1.1 : ℝ) ≤
      15 * periodDistance true
        (diagonalCoordinates (planarPlaquetteFaceCenter q))
        (diagonalCoordinates (planarPlaquetteFaceCenter r)) + 1 := by
  let x := planarPlaquetteFaceCenter q
  let y := planarPlaquetteFaceCenter r
  have hx := planarPlaquetteFaceCenter_onSurface q
  have hy := planarPlaquetteFaceCenter_onSurface r
  have hlip := steppedSurface_lipschitz P.referenceMonotone hx hy
  have hcoord (i : Fin 3) :
      |(cubeCoord q.1.1 i : ℝ) - (cubeCoord r.1.1 i : ℝ)| ≤
        15 * periodDistance true (diagonalCoordinates x) (diagonalCoordinates y) + 1 := by
    have hsum : |x i-y i| ≤ ∑ j : Fin 3, |x j-y j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j-y j)) (Finset.mem_univ i)
    have hxb := OnCubeFace.bounds (planarPlaquetteFaceCenter_onFace q) i
    have hyb := OnCubeFace.bounds (planarPlaquetteFaceCenter_onFace r) i
    have hxa : |x i-(cubeCoord q.1.1 i : ℝ)| ≤ 1/2 := by
      rcases hxb with ⟨hlo,hhi⟩
      rw [abs_le]
      constructor <;> linarith
    have hyb' : |y i-(cubeCoord r.1.1 i : ℝ)| ≤ 1/2 := by
      rcases hyb with ⟨hlo,hhi⟩
      rw [abs_le]
      constructor <;> linarith
    rw [abs_sub_comm] at hxa
    have htriangle :
        |(cubeCoord q.1.1 i : ℝ)-(cubeCoord r.1.1 i : ℝ)| ≤
          |(cubeCoord q.1.1 i : ℝ)-x i| + |x i-y i| +
            |y i-(cubeCoord r.1.1 i : ℝ)| := by
      calc
        _ = |((cubeCoord q.1.1 i : ℝ)-x i) + (x i-y i) +
              (y i-(cubeCoord r.1.1 i : ℝ))| := by congr 1 <;> ring
        _ ≤ |(cubeCoord q.1.1 i : ℝ)-x i| + |x i-y i| +
              |y i-(cubeCoord r.1.1 i : ℝ)| := by
          calc
            _ ≤ |((cubeCoord q.1.1 i : ℝ)-x i) + (x i-y i)| +
                |y i-(cubeCoord r.1.1 i : ℝ)| := abs_add_le _ _
            _ ≤ _ := by gcongr; exact abs_add_le _ _
    rw [show diagonalCoordinates x = diagonalCoordinates (planarPlaquetteFaceCenter q) by
      rfl, show diagonalCoordinates y = diagonalCoordinates (planarPlaquetteFaceCenter r) by rfl]
    have hsum' : |x i-y i| ≤
        ∑ j : Fin 3, |planarPlaquetteFaceCenter q j-planarPlaquetteFaceCenter r j| := by
      simpa [x,y] using hsum
    linarith [hxa, hyb', htriangle, hsum', hlip]
  have hcoordNat (i : Fin 3) :
      (Int.natAbs (cubeCoord q.1.1 i - cubeCoord r.1.1 i) : ℝ) ≤
        15 * periodDistance true
          (diagonalCoordinates (planarPlaquetteFaceCenter q))
          (diagonalCoordinates (planarPlaquetteFaceCenter r)) + 1 := by
    have hcast : ((Int.natAbs (cubeCoord q.1.1 i - cubeCoord r.1.1 i) : ℕ) : ℝ) =
        |(cubeCoord q.1.1 i : ℝ) - (cubeCoord r.1.1 i : ℝ)| := by
      have hz : (Int.natAbs (cubeCoord q.1.1 i - cubeCoord r.1.1 i) : ℤ) =
          |cubeCoord q.1.1 i - cubeCoord r.1.1 i| :=
        Int.natCast_natAbs _
      norm_cast at hz ⊢
      simpa [Int.cast_abs, Int.cast_sub] using hz
    rw [hcast]
    exact hcoord i
  unfold planarCubeLiftDistance
  simp only [Nat.cast_max]
  exact max_le_iff.mpr ⟨hcoordNat 0,
    max_le_iff.mpr ⟨hcoordNat 1, hcoordNat 2⟩⟩

private theorem planarPatternDiagonalDiameter_nonneg {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) : 0 ≤ planarPatternDiagonalDiameter P :=
  le_max_left _ _

private theorem planarPatternLiftDiameter_sourceBound {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) :
    (planarPatternLiftDiameter P : ℝ) ≤
      15 * planarPatternDiagonalDiameter P + 2 := by
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 15 * planarPatternDiagonalDiameter P + 1 by
      have hD := planarPatternDiagonalDiameter_nonneg P
      positivity)
  have hceilLe : (Nat.ceil (15 * planarPatternDiagonalDiameter P + 1) : ℝ) ≤
      15 * planarPatternDiagonalDiameter P + 2 := by linarith
  simpa [planarPatternLiftDiameter] using hceilLe

private theorem planarPatternCoordinateWidth {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) (i : Fin 3) :
    planarPatternCoordinateMax P i - planarPatternCoordinateMin P i ≤
      (planarPatternLiftDiameter P : ℤ) := by
  let values := planarPatternCoordinateValues P i
  have hnonempty : values.Nonempty :=
    Finset.image_nonempty.mpr (Finset.image_nonempty.mpr P.nonempty)
  have hminmem : values.min' hnonempty ∈ values := Finset.min'_mem _ _
  have hmaxmem : values.max' hnonempty ∈ values := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hminmem with ⟨c₀, hc₀, h₀⟩
  rcases Finset.mem_image.mp hc₀ with ⟨q₀, hq₀, rfl⟩
  rcases Finset.mem_image.mp hmaxmem with ⟨c₁, hc₁, h₁⟩
  rcases Finset.mem_image.mp hc₁ with ⟨q₁, hq₁, rfl⟩
  have hmin : planarPatternCoordinateMin P i = cubeCoord q₀.1.1 i := by
    simpa [values, planarPatternCoordinateMin, planarPatternCoordinateValues] using h₀.symm
  have hmax : planarPatternCoordinateMax P i = cubeCoord q₁.1.1 i := by
    simpa [values, planarPatternCoordinateMax, planarPatternCoordinateValues] using h₁.symm
  have hdiag := planarPlaquetteDistance_le_patternDiameter P q₀ q₁ hq₀ hq₁
  have hface := planarCubeLiftDistance_le_faceCenterDistance P q₀ q₁
  have hpairReal : (planarCubeLiftDistance q₀.1.1 q₁.1.1 : ℝ) ≤
      (planarPatternLiftDiameter P : ℝ) := by
    have hbase : (planarCubeLiftDistance q₀.1.1 q₁.1.1 : ℝ) ≤
        15 * planarPatternDiagonalDiameter P + 1 := by
      exact hface.trans (by nlinarith [hdiag])
    exact hbase.trans (Nat.le_ceil _)
  have hpair : planarCubeLiftDistance q₀.1.1 q₁.1.1 ≤ planarPatternLiftDiameter P := by
    exact_mod_cast hpairReal
  rw [hmin, hmax]
  have horder : planarPatternCoordinateMin P i ≤ planarPatternCoordinateMax P i := by
    unfold planarPatternCoordinateMin planarPatternCoordinateMax
    exact Finset.min'_le _ _ (Finset.max'_mem _ _)
  have horder' : cubeCoord q₀.1.1 i ≤ cubeCoord q₁.1.1 i := by
    rw [← hmin, ← hmax]
    exact horder
  have hcoord0 : Int.natAbs (q₁.1.1.1 - q₀.1.1.1) ≤ planarPatternLiftDiameter P := by
    have h := le_trans (le_max_left _ _) hpair
    have hs : Int.natAbs (q₁.1.1.1 - q₀.1.1.1) =
        Int.natAbs (q₀.1.1.1 - q₁.1.1.1) := by
      rw [show q₁.1.1.1 - q₀.1.1.1 = -(q₀.1.1.1 - q₁.1.1.1) by ring,
        Int.natAbs_neg]
    simpa [planarCubeLiftDistance] using hs ▸ h
  have hcoord1 : Int.natAbs (q₁.1.1.2.1 - q₀.1.1.2.1) ≤ planarPatternLiftDiameter P := by
    have h := le_trans (le_max_right _ _) hpair
    have hs : Int.natAbs (q₁.1.1.2.1 - q₀.1.1.2.1) =
        Int.natAbs (q₀.1.1.2.1 - q₁.1.1.2.1) := by
      rw [show q₁.1.1.2.1 - q₀.1.1.2.1 = -(q₀.1.1.2.1 - q₁.1.1.2.1) by ring,
        Int.natAbs_neg]
    have h' := le_trans (le_max_left _ _) h
    simpa [planarCubeLiftDistance] using hs ▸ h'
  have hcoord2 : Int.natAbs (q₁.1.1.2.2 - q₀.1.1.2.2) ≤ planarPatternLiftDiameter P := by
    have h := le_trans (le_max_right _ _) hpair
    have h' := le_trans (le_max_right _ _) h
    have hs : Int.natAbs (q₁.1.1.2.2 - q₀.1.1.2.2) =
        Int.natAbs (q₀.1.1.2.2 - q₁.1.1.2.2) := by
      rw [show q₁.1.1.2.2 - q₀.1.1.2.2 = -(q₀.1.1.2.2 - q₁.1.1.2.2) by ring,
        Int.natAbs_neg]
    simpa [planarCubeLiftDistance] using hs ▸ h'
  have habs : Int.natAbs (cubeCoord q₁.1.1 i - cubeCoord q₀.1.1 i) ≤
      planarPatternLiftDiameter P := by
    fin_cases i
    · simpa [cubeCoord] using hcoord0
    · simpa [cubeCoord] using hcoord1
    · simpa [cubeCoord] using hcoord2
  have hnat : (Int.natAbs (cubeCoord q₁.1.1 i - cubeCoord q₀.1.1 i) : ℤ) =
      cubeCoord q₁.1.1 i - cubeCoord q₀.1.1 i :=
    Int.natAbs_of_nonneg (by omega)
  have hcast : (Int.natAbs (cubeCoord q₁.1.1 i - cubeCoord q₀.1.1 i) : ℤ) ≤
      (planarPatternLiftDiameter P : ℤ) := by exact_mod_cast habs
  omega

private theorem planarFootprintDot_in_pattern {φ : Cube → Bool}
    (hgraph : IsGraphConfiguration φ) (P : PlanarSurfacePattern φ)
    (D : Finset Square)
    (hfoot : footprintPlaquettes φ (nbhd2 (D : Set Square)) ⊆ P.faces)
    {x : Square} (hx : x ∈ nbhd2 (D : Set Square)) :
    ∃ q ∈ P.faces, q.1.2 = 2 ∧ squareOfCube q.1.1 = x ∧
      q.1.1.2.2 + 1 = TiltedIsing.columnHeight φ x := by
  obtain ⟨q, hq, huniq⟩ := footprintColumnDot_recovery φ hgraph D hx
  exact ⟨q, hfoot hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩

private theorem planarLineExtrema {D : Finset Square} {v : Square} (hv : v ∈ D) :
    ∃ l r : ℤ, l ≤ v.1 ∧ v.1 ≤ r ∧ (l, v.2) ∈ D ∧ (r, v.2) ∈ D ∧
      (l - 1, v.2) ∉ D ∧ (r + 1, v.2) ∉ D := by
  let L := (D.filter fun x => x.2 = v.2).image fun x => x.1
  have hvL : v.1 ∈ L := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩
  have hL : L.Nonempty := ⟨v.1, hvL⟩
  let l := L.min' hL
  let r := L.max' hL
  have hlmem : l ∈ L := Finset.min'_mem _ _
  have hrmem : r ∈ L := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hlmem with ⟨wl, hwl, hwlx⟩
  rcases Finset.mem_image.mp hrmem with ⟨wr, hwr, hwrx⟩
  have hwlD : wl ∈ D := (Finset.mem_filter.mp hwl).1
  have hwlY : wl.2 = v.2 := (Finset.mem_filter.mp hwl).2
  have hwrD : wr ∈ D := (Finset.mem_filter.mp hwr).1
  have hwrY : wr.2 = v.2 := (Finset.mem_filter.mp hwr).2
  have hwlX : wl.1 = l := hwlx
  have hwrX : wr.1 = r := hwrx
  have hmin : l ≤ v.1 := Finset.min'_le _ _ hvL
  have hmax : v.1 ≤ r := Finset.le_max' _ _ hvL
  have hlnot : (l - 1, v.2) ∉ D := by
    intro hbad
    have hmem : l - 1 ∈ L := Finset.mem_image.mpr
      ⟨(l - 1, v.2), Finset.mem_filter.mpr ⟨hbad, rfl⟩, rfl⟩
    have h := Finset.min'_le _ _ hmem
    omega
  have hrnot : (r + 1, v.2) ∉ D := by
    intro hbad
    have hmem : r + 1 ∈ L := Finset.mem_image.mpr
      ⟨(r + 1, v.2), Finset.mem_filter.mpr ⟨hbad, rfl⟩, rfl⟩
    have h := Finset.le_max' _ _ hmem
    omega
  refine ⟨l, r, hmin, hmax, ?_, ?_, hlnot, hrnot⟩
  · have : (wl.1, wl.2) = (l, v.2) := Prod.ext hwlX hwlY
    rw [← this]
    exact hwlD
  · have : (wr.1, wr.2) = (r, v.2) := Prod.ext hwrX hwrY
    rw [← this]
    exact hwrD

private theorem planarLineAntitone (σ : Cube → Bool) (hσ : AntitoneIn 0 σ)
    (y z : ℤ) : Antitone (fun x : ℤ => σ (x, y, z)) := by
  apply antitone_int_of_succ_le
  intro x
  have hs := hσ (x, y, z)
  simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord] using hs

private theorem planarCombineColumn_eq_reference {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool) (x : Square)
    (hx : ∀ i, x ∉ D i) :
    column (combinePatches h D I) x = column (sosSpin h) x := by
  funext z
  change combinePatches h D I (x.1, x.2, z) = sosSpin h (x.1, x.2, z)
  unfold combinePatches
  have hn : ¬ ∃ i, squareOfCube (x.1, x.2, z) ∈ D i := by
    rintro ⟨i, hi⟩
    exact hx i (by simpa [squareOfCube] using hi)
  simp [hn]

private theorem planarOuterColumn_eq_reference {h : Square → ℤ}
    (A : Finset (PlanarOuterModification h)) (x : Square)
    (hx : ∀ a ∈ A, x ∉ a.support) :
    column (planarOuterIntermediate h A) x = column (sosSpin h) x := by
  let E := planarOuterFamilyEnumeration A
  let D : Fin A.card → Finset Square := fun i => (E i).val.support
  let I : Fin A.card → Cube → Bool := fun i => (E i).val.state
  have hno : ∀ i, x ∉ D i := fun i => hx (E i).val (E i).property
  change column (combinePatches h D I) x = column (sosSpin h) x
  exact planarCombineColumn_eq_reference h D I x hno

private theorem planarMem_nbhd2_of_dist {D : Finset Square} {a x : Square}
    (ha : a ∈ D) (hxa : sqStarDist x a ≤ 2) : x ∈ nbhd2 (D : Set Square) := by
  change sqStarDistToSet x (D : Set Square) ≤ 2
  have hle : sqStarDistToSet x (D : Set Square) ≤ (sqStarDist x a : WithTop ℕ) := by
    change sInf ((fun y => (sqStarDist x y : WithTop ℕ)) '' (D : Set Square)) ≤ _
    exact sInf_le ⟨a, ha, rfl⟩
  exact hle.trans (WithTop.coe_le_coe.mpr hxa)

private theorem planarSandwichEndpoints {a b x y : Bool}
    (hbX : b ≤ x) (haX : x ≤ a) (hbY : b ≤ y) (haY : y ≤ a)
    (hxy : x ≠ y) : b = false ∧ a = true := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp only [Bool.le_iff_imp] at * <;> simp_all

private theorem planarOuter_changedCube_box {φ : Cube → Bool}
    (hφ : Monotone3 φ) (hends : ∀ i : Fin 3, HasFiberEnds i φ)
    (P : PlanarSurfacePattern φ)
    (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
    (hA : PlanarOuterFamilySeparated A)
    (hfoot : ∀ a ∈ A,
      footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces)
    {c : Cube} (hc : planarOuterIntermediate (TiltedIsing.columnHeight φ) A c ≠ φ c) :
    InEnlargedPlanarPatternBox P 2 c := by
  classical
  let h := TiltedIsing.columnHeight φ
  let E := planarOuterFamilyEnumeration A
  let D : Fin A.card → Finset Square := fun i => (E i).val.support
  let I : Fin A.card → Cube → Bool := fun i => (E i).val.state
  let H := planarOuterIntermediate h A
  have hgraph : IsGraphConfiguration φ := planarMonotone3_graph φ hφ hends
  have href : φ = sosSpin h := by
    funext q
    rcases q with ⟨x, y, z⟩
    exact hgraph (x, y) z
  have hsepI : PairwiseSeparatedSupports D :=
    planarOuterIndexSeparated A hA
  have hpatch : ∀ i, IsPlaneModification (I i) h (D i) :=
    fun i => (E i).val.modification
  have hconnected : ∀ i, SqStarConnected (D i : Set Square) :=
    fun i => (E i).val.supportConnected
  have hsupport := polymerFactorization_plane_support h D I hsepI hpatch
  have hbase0 : AntitoneIn 0 (sosSpin h) := by
    rw [← href]
    exact planarMonotone3_antitoneIn φ hφ 0
  have hH0 : AntitoneIn 0 H := by
    change AntitoneIn 0 (combinePatches h D I)
    exact polymerFactorization_plane_antitone_insertion h D I hsepI hpatch 0
      hbase0 (fun i => (E i).val.monotoneX₂)
  have hc' : H c ≠ sosSpin h c := by
    change H c ≠ φ c at hc
    rw [href] at hc
    exact hc
  have hcolDiff : column H (squareOfCube c) ≠
      column (sosSpin h) (squareOfCube c) := by
    intro hcol
    apply hc'
    have hv := congrFun hcol c.2.2
    simpa [column, fiber, setCubeCoord, squareOfCube] using hv
  have hxUnion : squareOfCube c ∈ ⋃ i, (D i : Set Square) := by
    have hx : squareOfCube c ∈ PlaneDiffSupport H h := by
      exact hcolDiff
    rw [show H = combinePatches h D I by rfl] at hx
    rw [hsupport] at hx
    exact hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxUnion
  have hvi : squareOfCube c ∈ D i := hi
  obtain ⟨l, r, hvl, hvr, hlD, hrD, hlnot, hrnot⟩ :=
    planarLineExtrema hvi
  let v := squareOfCube c
  let eL : Square := (l - 1, v.2)
  let eR : Square := (r + 1, v.2)
  have hAdjL : SqStarAdj (l, v.2) eL := by
    refine ⟨?_, ?_⟩
    · intro he
      have h := congrArg Prod.fst he
      dsimp [eL] at h
      omega
    · have h₁ : l - (l - 1) = 1 := by omega
      have h₂ : v.2 - v.2 = 0 := by omega
      rw [h₁, h₂]
      norm_num [SqStarAdj]
  have hAdjR : SqStarAdj (r, v.2) eR := by
    refine ⟨?_, ?_⟩
    · intro he
      have h := congrArg Prod.fst he
      dsimp [eR] at h
      omega
    · have h₁ : r - (r + 1) = -1 := by omega
      have h₂ : v.2 - v.2 = 0 := by omega
      rw [h₁, h₂]
      norm_num [SqStarAdj]
  have hnoL : ∀ a ∈ A, eL ∉ a.support := by
    intro a ha hmem
    by_cases hae : a = (E i).val
    · subst a
      exact hlnot (by simpa [v, eL, squareOfCube] using hmem)
    · exact hA (E i).val (E i).property a ha (Ne.symm hae)
        (l, v.2) hlD eL hmem (Or.inr hAdjL)
  have hnoR : ∀ a ∈ A, eR ∉ a.support := by
    intro a ha hmem
    by_cases hae : a = (E i).val
    · subst a
      exact hrnot (by simpa [v, eR, squareOfCube] using hmem)
    · exact hA (E i).val (E i).property a ha (Ne.symm hae)
        (r, v.2) hrD eR hmem (Or.inr hAdjR)
  have hfoot_i := hfoot (E i).val (E i).property
  have hvNbhd : v ∈ nbhd2 (D i : Set Square) :=
    planarMem_nbhd2_of_dist hvi (by simp [v, squareOfCube, sqStarDist_eq_supDist])
  have hLNbhd : eL ∈ nbhd2 (D i : Set Square) :=
    planarMem_nbhd2_of_dist hlD (by simp [eL, v, squareOfCube, sqStarDist_eq_supDist])
  have hRNbhd : eR ∈ nbhd2 (D i : Set Square) :=
    planarMem_nbhd2_of_dist hrD (by simp [eR, v, squareOfCube, sqStarDist_eq_supDist])
  obtain ⟨qV, hqV, hqVdir, hqVsq, hqVheight⟩ :=
    planarFootprintDot_in_pattern hgraph P (D i) hfoot_i hvNbhd
  obtain ⟨qL, hqL, hqLdir, hqLsq, hqLheight⟩ :=
    planarFootprintDot_in_pattern hgraph P (D i) hfoot_i hLNbhd
  obtain ⟨qR, hqR, hqRdir, hqRsq, hqRheight⟩ :=
    planarFootprintDot_in_pattern hgraph P (D i) hfoot_i hRNbhd
  have hleftColumn := planarOuterColumn_eq_reference (h := h) A eL hnoL
  have hrightColumn := planarOuterColumn_eq_reference (h := h) A eR hnoR
  have hlineH := planarLineAntitone H hH0 v.2 c.2.2
  have hlineφ := planarLineAntitone φ (planarMonotone3_antitoneIn φ hφ 0)
    v.2 c.2.2
  have hleftle : l - 1 ≤ v.1 := by dsimp [v]; omega
  have hrightge : v.1 ≤ r + 1 := by dsimp [v]; omega
  have hHleft : H (v.1, v.2, c.2.2) ≤ H (eL.1, eL.2, c.2.2) :=
    hlineH hleftle
  have hHright : H (eR.1, eR.2, c.2.2) ≤ H (v.1, v.2, c.2.2) :=
    hlineH hrightge
  have hφleft : φ (v.1, v.2, c.2.2) ≤ φ (eL.1, eL.2, c.2.2) :=
    hlineφ hleftle
  have hφright : φ (eR.1, eR.2, c.2.2) ≤ φ (v.1, v.2, c.2.2) :=
    hlineφ hrightge
  have hleftEq : H (eL.1, eL.2, c.2.2) = φ (eL.1, eL.2, c.2.2) := by
    have hv' := congrFun hleftColumn c.2.2
    simpa [column, fiber, setCubeCoord, href] using hv'
  have hrightEq : H (eR.1, eR.2, c.2.2) = φ (eR.1, eR.2, c.2.2) := by
    have hv' := congrFun hrightColumn c.2.2
    simpa [column, fiber, setCubeCoord, href] using hv'
  have hmidneq : H (v.1, v.2, c.2.2) ≠ φ (v.1, v.2, c.2.2) := by
    intro heq
    apply hc'
    calc
      H c = φ c := by simpa [v, squareOfCube] using heq
      _ = sosSpin h c := congrFun href c
  have hrightOrder : φ (eR.1, eR.2, c.2.2) ≤ H (v.1, v.2, c.2.2) := by
    rw [← hrightEq]
    exact hHright
  have hleftOrder : H (v.1, v.2, c.2.2) ≤ φ (eL.1, eL.2, c.2.2) := by
    rw [← hleftEq]
    exact hHleft
  have hendValues := planarSandwichEndpoints hrightOrder hleftOrder hφright hφleft hmidneq
  have hzLo : h eR ≤ c.2.2 := by
    have hgraphR := hgraph eR c.2.2
    rw [hendValues.1] at hgraphR
    have hnot : ¬ c.2.2 < columnHeight φ eR := by simpa using hgraphR
    change columnHeight φ eR ≤ c.2.2
    omega
  have hzHi : c.2.2 < h eL := by
    have hgraphL := hgraph eL c.2.2
    rw [hendValues.2] at hgraphL
    have hlt : c.2.2 < columnHeight φ eL := by simpa using hgraphL
    change c.2.2 < columnHeight φ eL
    exact hlt
  have hqVx : qV.1.1.1 = v.1 := by
    have h := congrArg Prod.fst hqVsq
    simpa [squareOfCube] using h
  have hqVy : qV.1.1.2.1 = v.2 := by
    have h := congrArg Prod.snd hqVsq
    simpa [squareOfCube] using h
  have hqLx : qL.1.1.1 = eL.1 := by
    have h := congrArg Prod.fst hqLsq
    simpa [squareOfCube] using h
  have hqRx : qR.1.1.1 = eR.1 := by
    have h := congrArg Prod.fst hqRsq
    simpa [squareOfCube] using h
  have hqLz : c.2.2 ≤ qL.1.1.2.2 := by
    change c.2.2 < columnHeight φ eL at hzHi
    omega
  have hqRz : qR.1.1.2.2 ≤ c.2.2 := by
    change columnHeight φ eR ≤ c.2.2 at hzLo
    omega
  intro j
  fin_cases j
  · constructor
    · have hm := planarPatternMin_le P qV hqV 0
      have hm' : planarPatternCoordinateMin P 0 ≤ c.1 := by
        simpa [cubeCoord, v, squareOfCube, hqVx] using hm
      change planarPatternCoordinateMin P 0 - 2 ≤ c.1
      omega
    · have hM := planarPattern_le_max P qV hqV 0
      have hM' : c.1 ≤ planarPatternCoordinateMax P 0 := by
        simpa [cubeCoord, v, squareOfCube, hqVx] using hM
      change c.1 ≤ planarPatternCoordinateMax P 0 + 2
      omega
  · constructor
    · have hm := planarPatternMin_le P qV hqV 1
      have hm' : planarPatternCoordinateMin P 1 ≤ c.2.1 := by
        simpa [cubeCoord, v, squareOfCube, hqVy] using hm
      change planarPatternCoordinateMin P 1 - 2 ≤ c.2.1
      omega
    · have hM := planarPattern_le_max P qV hqV 1
      have hM' : c.2.1 ≤ planarPatternCoordinateMax P 1 := by
        simpa [cubeCoord, v, squareOfCube, hqVy] using hM
      change c.2.1 ≤ planarPatternCoordinateMax P 1 + 2
      omega
  · constructor
    · have hm := planarPatternMin_le P qR hqR 2
      have hz := hqRz
      simp [cubeCoord] at hm ⊢
      omega
    · have hM := planarPattern_le_max P qL hqL 2
      have hz := hqLz
      simp [cubeCoord] at hM ⊢
      omega

private theorem planarPatternBoxDistance {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) {c d : Cube}
    (hc : InEnlargedPlanarPatternBox P 3 c)
    (hd : InEnlargedPlanarPatternBox P 3 d) :
    planarCubeLiftDistance c d ≤ 6 * (1 + planarPatternLiftDiameter P) := by
  have hcoord (i : Fin 3) :
      Int.natAbs (cubeCoord c i - cubeCoord d i) ≤ planarPatternLiftDiameter P + 6 := by
    have hci := hc i
    have hdi := hd i
    have hwidth := planarPatternCoordinateWidth P i
    have hpos : cubeCoord c i - cubeCoord d i ≤
        (planarPatternLiftDiameter P : ℤ) + 6 := by omega
    have hneg : cubeCoord d i - cubeCoord c i ≤
        (planarPatternLiftDiameter P : ℤ) + 6 := by omega
    by_cases hsign : 0 ≤ cubeCoord c i - cubeCoord d i
    · have habs : (Int.natAbs (cubeCoord c i - cubeCoord d i) : ℤ) =
          cubeCoord c i - cubeCoord d i := Int.natAbs_of_nonneg hsign
      have hcast : (Int.natAbs (cubeCoord c i - cubeCoord d i) : ℤ) ≤
          (planarPatternLiftDiameter P + 6 : ℕ) := by
        rw [habs]
        exact_mod_cast hpos
      exact_mod_cast hcast
    · have hnat : Int.natAbs (cubeCoord c i - cubeCoord d i) =
          Int.natAbs (cubeCoord d i - cubeCoord c i) := by
        rw [show cubeCoord c i - cubeCoord d i =
          -(cubeCoord d i - cubeCoord c i) by ring, Int.natAbs_neg]
      rw [hnat]
      have hsign' : 0 ≤ cubeCoord d i - cubeCoord c i := by omega
      have habs : (Int.natAbs (cubeCoord d i - cubeCoord c i) : ℤ) =
          cubeCoord d i - cubeCoord c i := Int.natAbs_of_nonneg hsign'
      have hcast : (Int.natAbs (cubeCoord d i - cubeCoord c i) : ℤ) ≤
          (planarPatternLiftDiameter P + 6 : ℕ) := by
        rw [habs]
        exact_mod_cast hneg
      exact_mod_cast hcast
  have hdist : planarCubeLiftDistance c d ≤ planarPatternLiftDiameter P + 6 := by
    unfold planarCubeLiftDistance
    exact max_le_iff.mpr ⟨by simpa [cubeCoord] using hcoord 0,
      max_le_iff.mpr ⟨by simpa [cubeCoord] using hcoord 1,
        by simpa [cubeCoord] using hcoord 2⟩⟩
  omega

private theorem planarBoxRadius_mono {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    {r s : ℤ} (hrs : r ≤ s) {c : Cube}
    (hc : InEnlargedPlanarPatternBox P r c) : InEnlargedPlanarPatternBox P s c := by
  intro i
  rcases hc i with ⟨hlo, hhi⟩
  exact ⟨by omega, by omega⟩

private theorem planarBox_of_successor {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) {c : Cube} (i : Fin 3)
    (hc : InEnlargedPlanarPatternBox P 2 (c + TiltedIsing.unitVec i)) :
    InEnlargedPlanarPatternBox P 3 c := by
  intro j
  have hj := hc j
  fin_cases i <;> fin_cases j <;>
    simp [InEnlargedPlanarPatternBox, cubeCoord, TiltedIsing.unitVec] at hj ⊢ <;> omega

private theorem planarOuter_newFace_box {φ : Cube → Bool}
    (hφ : Monotone3 φ) (hends : ∀ i : Fin 3, HasFiberEnds i φ)
    (P : PlanarSurfacePattern φ)
    (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
    (hA : PlanarOuterFamilySeparated A)
    (hfoot : ∀ a ∈ A,
      footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces)
    {c : Cube} {i : Fin 3}
    (hface : IsSurfacePlaquette (planarOuterIntermediate
      (TiltedIsing.columnHeight φ) A) c i)
    (hnot : ¬ IsSurfacePlaquette φ c i) : InEnlargedPlanarPatternBox P 3 c := by
  let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
  by_cases hc : H c ≠ φ c
  · exact planarBoxRadius_mono P (by norm_num)
      (planarOuter_changedCube_box hφ hends P A hA hfoot hc)
  · have heq : H c = φ c := Classical.not_not.mp hc
    have htop : H (c + TiltedIsing.unitVec i) ≠ φ (c + TiltedIsing.unitVec i) := by
      intro htopEq
      apply hnot
      exact ⟨heq.symm ▸ hface.1, htopEq.symm ▸ hface.2⟩
    have htopBox := planarOuter_changedCube_box hφ hends P A hA hfoot htop
    exact planarBox_of_successor P i htopBox

/-- The planar outer-confinement assertion. A finite connected patch `P` is a set of reference
surface plaquettes, and `hfoot` is exactly the source inclusion `P_α ⊆ P`. The resulting patch
keeps the old plaquettes that remain present and includes every newly created face. Its lift is
confined to a radius-three enlargement, with diameter measured in the source diagonal-plane
metric and a uniform constant (Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_outerConfinement {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ)
    (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
    (hA : PlanarOuterFamilySeparated A)
    (hfoot : ∀ a ∈ A,
      footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) :
    let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
    (∀ c, H c ≠ φ c → InEnlargedPlanarPatternBox P 2 c) ∧
      (∀ c i, IsSurfacePlaquette H c i → ¬ IsSurfacePlaquette φ c i →
        InEnlargedPlanarPatternBox P 3 c) ∧
      PlanarOuterPatternDiameterBound P H := by
  dsimp
  let h := TiltedIsing.columnHeight φ
  let H := planarOuterIntermediate h A
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    exact planarOuter_changedCube_box P.referenceMonotone P.referenceFiberEnds P A hA hfoot hc
  · intro c i hface hnot
    exact planarOuter_newFace_box P.referenceMonotone P.referenceFiberEnds P A hA hfoot hface hnot
  · intro c hc d hd
    have hcbox : InEnlargedPlanarPatternBox P 3 c := by
      rcases hc with ⟨q, hq, hbase, hface⟩ | ⟨i, hface, hnot⟩
      · have hbasebox : InEnlargedPlanarPatternBox P 0 c := by
          intro j
          have hmin := planarPatternMin_le P q hq j
          have hmax := planarPattern_le_max P q hq j
          rw [hbase] at hmin hmax
          exact ⟨by simpa using hmin, by simpa using hmax⟩
        exact planarBoxRadius_mono P (by norm_num) hbasebox
      · exact planarOuter_newFace_box P.referenceMonotone P.referenceFiberEnds P A hA hfoot hface hnot
    have hdbox : InEnlargedPlanarPatternBox P 3 d := by
      rcases hd with ⟨q, hq, hbase, hface⟩ | ⟨i, hface, hnot⟩
      · have hbasebox : InEnlargedPlanarPatternBox P 0 d := by
          intro j
          have hmin := planarPatternMin_le P q hq j
          have hmax := planarPattern_le_max P q hq j
          rw [hbase] at hmin hmax
          exact ⟨by simpa using hmin, by simpa using hmax⟩
        exact planarBoxRadius_mono P (by norm_num) hbasebox
      · exact planarOuter_newFace_box P.referenceMonotone P.referenceFiberEnds P A hA hfoot hface hnot
    have hbox := planarPatternBoxDistance P hcbox hdbox
    have hboxReal : (planarCubeLiftDistance c d : ℝ) ≤
        6 * (1 + (planarPatternLiftDiameter P : ℝ)) := by exact_mod_cast hbox
    have hsource := planarPatternLiftDiameter_sourceBound P
    have hDnonneg := planarPatternDiagonalDiameter_nonneg P
    calc
      (planarCubeLiftDistance c d : ℝ) ≤
          6 * (1 + (planarPatternLiftDiameter P : ℝ)) := hboxReal
      _ ≤ 6 * (1 + (15 * planarPatternDiagonalDiameter P + 2)) := by
        gcongr
      _ ≤ 100 * (1 + planarPatternDiagonalDiameter P) := by nlinarith

/- Statement — `lem:sos-small-locality#outer-confinement`

Lean statement verbatim:
```lean
theorem sosSmallLocality_outerConfinement {φ : Cube → Bool}
  (P : PlanarSurfacePattern φ) (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
  (hA : PlanarOuterFamilySeparated A)
  (hfoot : ∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) :
  let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
  (∀ c, H c ≠ φ c → InEnlargedPlanarPatternBox P 2 c) ∧
  (∀ c i, IsSurfacePlaquette H c i → ¬ IsSurfacePlaquette φ c i →
    InEnlargedPlanarPatternBox P 3 c) ∧ PlanarOuterPatternDiameterBound P H
```

* `P`, its connectedness, and the finite family `A` are the source geometric objects.
* `hA` and `hfoot` are support compatibility and the reference-footprint inclusion.
* The conclusion is the pair of box-confinement clauses and the uniform diameter bound for `P^H`.
-/

/-- The transverse coordinate box of a planar pattern in sorting direction `i`.  The two
coordinates are those of `axisPlanePoint i`; its radius is measured in the integer lattice.
(the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def planarPatternAxisBox {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (i : Fin 3) (r : ℤ) : Set Square :=
  match i with
  | 0 => {v | planarPatternCoordinateMin P 1 - r ≤ v.1 ∧
      v.1 ≤ planarPatternCoordinateMax P 1 + r ∧
      planarPatternCoordinateMin P 2 - r ≤ v.2 ∧
      v.2 ≤ planarPatternCoordinateMax P 2 + r}
  | 1 => {v | planarPatternCoordinateMin P 0 - r ≤ v.1 ∧
      v.1 ≤ planarPatternCoordinateMax P 0 + r ∧
      planarPatternCoordinateMin P 2 - r ≤ v.2 ∧
      v.2 ≤ planarPatternCoordinateMax P 2 + r}
  | 2 => {v | planarPatternCoordinateMin P 0 - r ≤ v.1 ∧
      v.1 ≤ planarPatternCoordinateMax P 0 + r ∧
      planarPatternCoordinateMin P 1 - r ≤ v.2 ∧
      v.2 ≤ planarPatternCoordinateMax P 1 + r}

/-- The union of the radius-two neighborhoods of an outer family. -/
def planarOuterFamilyNeighborhood {h : Square → ℤ}
    (A : Finset (PlanarOuterModification h)) : Set Square :=
  {x | ∃ a ∈ A, x ∈ nbhd2 (a.support : Set Square)}

/-- Normal-`x₂` dots retained in the intermediate patch or newly created by the outer family. -/
def planarOuterUpdatedNormalX₂Dots {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (H : Cube → Bool) : Set Square :=
  {v | ∃ c, c ∈ planarOuterPatternUpdate P H ∧ IsSurfacePlaquette H c 1 ∧
      axisPlanePoint 1 c = v}

/-- A finite inner support whose two-square footprint is read from the normal-`x₂` dots of
the intermediate patch (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def PlanarInnerSupportFootprint {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
    (H : Cube → Bool) (D : Finset Square) : Prop :=
  ∀ v ∈ nbhd2 (D : Set Square), v ∈ planarOuterUpdatedNormalX₂Dots P H

private theorem compactPositiveSlopes_bothLower (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p ∈ K, c ≤ p.1 ∧ c ≤ p.2 := by
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmin₁⟩ := hK.1.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q, hq, hmin₂⟩ := hK.1.exists_isMinOn hne continuous_snd.continuousOn
    let c := min 1 (min p.1 q.2)
    have hc : 0 < c := by
      dsimp [c]
      exact lt_min zero_lt_one (lt_min (hK.2 p hp).1 (hK.2 q hq).2)
    refine ⟨c, hc, min_le_left _ _, ?_⟩
    intro r hr
    have h₁ := hmin₁ hr
    have h₂ := hmin₂ hr
    constructor
    · exact ((min_le_right 1 (min p.1 q.2)).trans
        (min_le_left p.1 q.2)).trans h₁
    · exact ((min_le_right 1 (min p.1 q.2)).trans
        (min_le_right p.1 q.2)).trans h₂
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro p hp
    exact (hne ⟨p, hp⟩).elim

private theorem planarPatternAxisBox_width {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ) (i : Fin 3) (r : ℕ)
    {v w : Square} (hv : v ∈ planarPatternAxisBox P i (r : ℤ))
    (hw : w ∈ planarPatternAxisBox P i (r : ℤ)) :
    max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| ≤
      (planarPatternLiftDiameter P : ℝ) + 2 * r := by
  have hwidth (j : Fin 3) :
      planarPatternCoordinateMax P j - planarPatternCoordinateMin P j ≤
        (planarPatternLiftDiameter P : ℤ) := planarPatternCoordinateWidth P j
  fin_cases i
  · simp only [planarPatternAxisBox, Set.mem_setOf_eq] at hv hw
    have h₁ : |v.1 - w.1| ≤ (planarPatternLiftDiameter P : ℤ) + 2 * (r : ℤ) := by
      rw [abs_le]
      exact ⟨by have := hwidth 1; omega, by have := hwidth 1; omega⟩
    have h₂ : |v.2 - w.2| ≤ (planarPatternLiftDiameter P : ℤ) + 2 * (r : ℤ) := by
      rw [abs_le]
      exact ⟨by have := hwidth 2; omega, by have := hwidth 2; omega⟩
    have h₁' : |((v.1 : ℝ) - (w.1 : ℝ))| ≤
        (planarPatternLiftDiameter P : ℝ) + 2 * r := by exact_mod_cast h₁
    have h₂' : |((v.2 : ℝ) - (w.2 : ℝ))| ≤
        (planarPatternLiftDiameter P : ℝ) + 2 * r := by exact_mod_cast h₂
    exact max_le_iff.mpr ⟨h₁', h₂'⟩
  · simp only [planarPatternAxisBox, Set.mem_setOf_eq] at hv hw
    have h₁ : |v.1 - w.1| ≤ (planarPatternLiftDiameter P : ℤ) + 2 * (r : ℤ) := by
      rw [abs_le]
      exact ⟨by have := hwidth 0; omega, by have := hwidth 0; omega⟩
    have h₂ : |v.2 - w.2| ≤ (planarPatternLiftDiameter P : ℤ) + 2 * (r : ℤ) := by
      rw [abs_le]
      exact ⟨by have := hwidth 2; omega, by have := hwidth 2; omega⟩
    have h₁' : |((v.1 : ℝ) - (w.1 : ℝ))| ≤
        (planarPatternLiftDiameter P : ℝ) + 2 * r := by exact_mod_cast h₁
    have h₂' : |((v.2 : ℝ) - (w.2 : ℝ))| ≤
        (planarPatternLiftDiameter P : ℝ) + 2 * r := by exact_mod_cast h₂
    exact max_le_iff.mpr ⟨h₁', h₂'⟩
  · simp only [planarPatternAxisBox, Set.mem_setOf_eq] at hv hw
    have h₁ : |v.1 - w.1| ≤ (planarPatternLiftDiameter P : ℤ) + 2 * (r : ℤ) := by
      rw [abs_le]
      exact ⟨by have := hwidth 0; omega, by have := hwidth 0; omega⟩
    have h₂ : |v.2 - w.2| ≤ (planarPatternLiftDiameter P : ℤ) + 2 * (r : ℤ) := by
      rw [abs_le]
      exact ⟨by have := hwidth 1; omega, by have := hwidth 1; omega⟩
    have h₁' : |((v.1 : ℝ) - (w.1 : ℝ))| ≤
        (planarPatternLiftDiameter P : ℝ) + 2 * r := by exact_mod_cast h₁
    have h₂' : |((v.2 : ℝ) - (w.2 : ℝ))| ≤
        (planarPatternLiftDiameter P : ℝ) + 2 * r := by exact_mod_cast h₂
    exact max_le_iff.mpr ⟨h₁', h₂'⟩

/-- Face centers in a finite planar pattern, viewed in the diagonal chart. -/
def planarPatternFaceCenters {φ : Cube → Bool} (P : PlanarSurfacePattern φ) :
    Set DiagonalPoint :=
  {x | ∃ q ∈ P.faces, x = diagonalCoordinates (planarPlaquetteFaceCenter q)}

private theorem axisPeriod_lower_bound (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (c : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) {v : Square}
    (hv : v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range) (hne : v ≠ 0) :
    c * (n : ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)| := by
  obtain ⟨p, hp⟩ := hv
  have hnat (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz' : z.natAbs ≠ 0 := by simpa using hz
    have hz'' : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr hz'
    have hzcast : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      have hzint : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      have hzreal := congrArg (fun a : ℤ => (a : ℝ)) hzint
      simpa only [Int.cast_natCast, Int.cast_abs] using hzreal
    have hzbound : (1 : ℝ) ≤ ((z.natAbs : ℕ) : ℝ) := by exact_mod_cast hz''
    rw [hzcast] at hzbound
    exact hzbound
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hθ₁pos : (0 : ℝ) < (Θ₁ : ℝ) := by exact_mod_cast Θ₁.pos
  have hθ₂pos : (0 : ℝ) < (Θ₂ : ℝ) := by exact_mod_cast Θ₂.pos
  have hnbase : c * ((n : ℕ) : ℝ) ≤ (n : ℕ) := by nlinarith
  fin_cases i
  · have hv' : v = (p.2 * (n : ℕ), -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ)) := by
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using hp.symm
    by_cases hp₂ : p.2 = 0
    · have hp₁ : p.1 ≠ 0 := by
        intro hz
        apply hne
        rw [hv', hp₂, hz]
        simp
      have hcoord : |(v.2 : ℝ)| = |(p.1 : ℝ)| * (Θ₁ : ℝ) := by
        rw [hv']
        simp [hp₂, Int.cast_mul, Int.cast_sub, Int.cast_neg, abs_mul,
          abs_of_nonneg hθ₁pos.le]
      rw [hcoord]
      have hmul : (Θ₁ : ℝ) ≤ |(p.1 : ℝ)| * (Θ₁ : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.1 hp₁) hθ₁pos.le
      exact (hθ₁.trans hmul).trans (le_max_right _ _)
    · have hcoord : |(v.1 : ℝ)| = |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.2 hp₂) hn.le
      exact (hnbase.trans hmul).trans (le_max_left _ _)
  · have hv' : v = (p.1 * (n : ℕ), -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ)) := by
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using hp.symm
    by_cases hp₁ : p.1 = 0
    · have hp₂ : p.2 ≠ 0 := by
        intro hz
        apply hne
        rw [hv', hp₁, hz]
        simp
      have hcoord : |(v.2 : ℝ)| = |(p.2 : ℝ)| * (Θ₂ : ℝ) := by
        rw [hv']
        simp [hp₁, Int.cast_mul, Int.cast_sub, Int.cast_neg, abs_mul,
          abs_of_nonneg hθ₂pos.le]
      rw [hcoord]
      have hmul : (Θ₂ : ℝ) ≤ |(p.2 : ℝ)| * (Θ₂ : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.2 hp₂) hθ₂pos.le
      exact (hθ₂.trans hmul).trans (le_max_right _ _)
    · have hcoord : |(v.1 : ℝ)| = |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.1 hp₁) hn.le
      exact (hnbase.trans hmul).trans (le_max_left _ _)
  · have hv' : v = (p.1 * (n : ℕ), p.2 * (n : ℕ)) := by
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using hp.symm
    by_cases hp₁ : p.1 = 0
    · have hp₂ : p.2 ≠ 0 := by
        intro hz
        apply hne
        rw [hv', hp₁, hz]
        simp
      have hcoord : |(v.2 : ℝ)| = |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.2 hp₂) hn.le
      exact (hnbase.trans hmul).trans (le_max_right _ _)
    · have hcoord : |(v.1 : ℝ)| = |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.1 hp₁) hn.le
      exact (hnbase.trans hmul).trans (le_max_left _ _)

private theorem axisQuotient_injOn_of_width (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (c : ℝ) (hshort : ∀ v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range, v ≠ 0 →
      c * (n : ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)|)
    (B : Set Square)
    (hwidth : ∀ x ∈ B, ∀ y ∈ B,
      max |((x.1 : ℝ) - (y.1 : ℝ))| |((x.2 : ℝ) - (y.2 : ℝ))| < c * (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) B := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ (axisPeriodMap n Θ₁ Θ₂ i).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  by_cases hzero : x - y = 0
  · exact sub_eq_zero.mp hzero
  · have hlow := hshort (x-y) hperiod hzero
    have hhi := hwidth x hx y hy
    have hlow' : c * (n : ℝ) ≤
        max |((x.1 : ℝ) - (y.1 : ℝ))| |((x.2 : ℝ) - (y.2 : ℝ))| := by
      simpa only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] using hlow
    exact False.elim ((not_lt_of_ge hlow' hhi))

private theorem physicalCubeQuotient_injOn_of_coordinate_width
    (n Θ₁ Θ₂ : ℕ+) (B : Set Cube)
    (hwidth : ∀ x ∈ B, ∀ y ∈ B, ∀ i : Fin 3,
      |(cubeCoord x i : ℝ) - (cubeCoord y i : ℝ)| < (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) B := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ physicalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨p, hp⟩ := hperiod
  have hfirst : p.1 = 0 := by
    by_contra hne
    have hpcoord : p.1 * (n : ℕ) = (x-y).1 := by
      simpa [physicalPeriods] using congrArg (fun q : Cube => q.1) hp
    have hpNat : p.1.natAbs ≠ 0 := by simpa using hne
    have hpNat' : 1 ≤ p.1.natAbs := Nat.one_le_iff_ne_zero.mpr hpNat
    have heqAbs := congrArg Int.natAbs hpcoord
    have heqAbs' : p.1.natAbs * (n : ℕ) = ((x-y).1).natAbs := by
      simpa [Int.natAbs_mul] using heqAbs
    have hsmall := hwidth x hx y hy 0
    have hsmallZ : |(x-y).1| < (n : ℤ) := by
      have hsmall' : |((x-y).1 : ℝ)| < (n : ℝ) := by simpa [cubeCoord] using hsmall
      exact_mod_cast hsmall'
    have hsmallNatZ : (((x-y).1).natAbs : ℤ) < (n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hsmallZ
    have hsmallNat : ((x-y).1).natAbs < n := by exact_mod_cast hsmallNatZ
    have hmul : (n : ℕ) ≤ p.1.natAbs * (n : ℕ) := by
      calc
        (n : ℕ) = 1 * (n : ℕ) := by simp
        _ ≤ p.1.natAbs * (n : ℕ) := Nat.mul_le_mul_right (n : ℕ) hpNat'
    rw [heqAbs'] at hmul
    exact (not_lt_of_ge hmul) hsmallNat
  have hsecond : p.2 = 0 := by
    by_contra hne
    have hpcoord : p.2 * (n : ℕ) = (x-y).2.1 := by
      simpa [physicalPeriods] using congrArg (fun q : Cube => q.2.1) hp
    have hpNat : p.2.natAbs ≠ 0 := by simpa using hne
    have hpNat' : 1 ≤ p.2.natAbs := Nat.one_le_iff_ne_zero.mpr hpNat
    have heqAbs := congrArg Int.natAbs hpcoord
    have heqAbs' : p.2.natAbs * (n : ℕ) = ((x-y).2.1).natAbs := by
      simpa [Int.natAbs_mul] using heqAbs
    have hsmall := hwidth x hx y hy 1
    have hsmallZ : |(x-y).2.1| < (n : ℤ) := by
      have hsmall' : |((x-y).2.1 : ℝ)| < (n : ℝ) := by simpa [cubeCoord] using hsmall
      exact_mod_cast hsmall'
    have hsmallNatZ : (((x-y).2.1).natAbs : ℤ) < (n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hsmallZ
    have hsmallNat : ((x-y).2.1).natAbs < n := by exact_mod_cast hsmallNatZ
    have hmul : (n : ℕ) ≤ p.2.natAbs * (n : ℕ) := by
      calc
        (n : ℕ) = 1 * (n : ℕ) := by simp
        _ ≤ p.2.natAbs * (n : ℕ) := Nat.mul_le_mul_right (n : ℕ) hpNat'
    rw [heqAbs'] at hmul
    exact (not_lt_of_ge hmul) hsmallNat
  have hzero : physicalPeriods n Θ₁ Θ₂ p = 0 := by
    simp [physicalPeriods, hfirst, hsecond]
  have hxy : x - y = 0 := by rw [← hp, hzero]
  exact sub_eq_zero.mp hxy

/-- A radius-two outer support neighborhood is contained in the normal-`x₁` coordinate box
of the reference patch. -/
private theorem planarOuterFamilyNeighborhood_subset_box {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ)
    (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
    (hfoot : ∀ a ∈ A,
      footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) :
    planarOuterFamilyNeighborhood A ⊆ planarPatternAxisBox P 2 0 := by
  classical
  have hgraph := planarMonotone3_graph φ P.referenceMonotone P.referenceFiberEnds
  rintro x ⟨a, ha, hx⟩
  obtain ⟨q, hq, haxis, hsq, _⟩ :=
    planarFootprintDot_in_pattern hgraph P a.support (hfoot a ha) hx
  have hmin₁ := planarPatternMin_le P q hq 0
  have hmax₁ := planarPattern_le_max P q hq 0
  have hmin₂ := planarPatternMin_le P q hq 1
  have hmax₂ := planarPattern_le_max P q hq 1
  have hx1 : x.1 = cubeCoord q.1.1 0 := by
    have h := congrArg Prod.fst hsq
    simpa [squareOfCube, cubeCoord] using h.symm
  have hx2 : x.2 = cubeCoord q.1.1 1 := by
    have h := congrArg Prod.snd hsq
    simpa [squareOfCube, cubeCoord] using h.symm
  simp only [planarPatternAxisBox, Set.mem_setOf_eq]
  exact ⟨by simpa [hx1] using hmin₁, by simpa [hx1] using hmax₁,
    by simpa [hx2] using hmin₂, by simpa [hx2] using hmax₂⟩

/-- Every normal-`x₂` dot of the updated intermediate patch is in the radius-three box. -/
private theorem planarOuterUpdatedNormalX₂Dots_subset_box {φ : Cube → Bool}
    (P : PlanarSurfacePattern φ)
    (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
    (hA : PlanarOuterFamilySeparated A)
    (hfoot : ∀ a ∈ A,
      footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) :
    let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
    planarOuterUpdatedNormalX₂Dots P H ⊆ planarPatternAxisBox P 1 3 := by
  classical
  let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
  have hconf := sosSmallLocality_outerConfinement P A hA hfoot
  dsimp at hconf
  change ∀ v : Square, v ∈ planarOuterUpdatedNormalX₂Dots P H →
    v ∈ planarPatternAxisBox P 1 3
  intro v hv
  change ∃ c : Cube, c ∈ planarOuterPatternUpdate P H ∧ IsSurfacePlaquette H c 1 ∧
    axisPlanePoint 1 c = v at hv
  obtain ⟨c, hc, hface, rfl⟩ := hv
  have hbox : InEnlargedPlanarPatternBox P 3 c := by
    rcases hc with ⟨q, hq, rfl, hretained⟩ | ⟨i, hnew, hnot⟩
    · intro j
      exact ⟨by have := planarPatternMin_le P q hq j; omega,
        by have := planarPattern_le_max P q hq j; omega⟩
    · exact hconf.2.1 c i hnew hnot
  have h0 := hbox 0
  have h2 := hbox 2
  simp [planarPatternAxisBox, InEnlargedPlanarPatternBox, axisPlanePoint,
    cubeCoord] at h0 h2 ⊢
  exact ⟨h0.1, h0.2, h2.1, h2.2⟩

/-- Uniform choice of the source's `η_*` and the large-size threshold, giving the lifted
patch, outer and inner support embeddings and the normal-`x₂` box bound
(the proof of Lemma 4.13 [`lem:sos-small-locality`]). The axis quotient injections are stated in physical
coordinates for every `i: Fin 3`. -/
theorem sosSmallLocality_chooseEta (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (∀ p ∈ K, c ≤ p.1 ∧ c ≤ p.2) ∧
      ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ n →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ φ : Cube → Bool,
          ∀ P : PlanarSurfacePattern φ,
            planarPatternDiagonalDiameter P ≤ η * (n : ℕ) →
            ∀ A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)),
              PlanarOuterFamilySeparated A →
              (∀ a ∈ A,
                footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) →
              let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
              (∀ x ∈ planarOuterPatternUpdate P H,
                InEnlargedPlanarPatternBox P 3 x) ∧
              (Set.InjOn (QuotientAddGroup.mk :
                  Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
                  {x | InEnlargedPlanarPatternBox P 3 x}) ∧
              (Set.InjOn (flatTorusProjection n Θ₁ Θ₂)
                  (planarPatternFaceCenters P)) ∧
              (∀ i : Fin 3, Set.InjOn (QuotientAddGroup.mk :
                  Square → AxisSquareTorus n Θ₁ Θ₂ i)
                  (planarOuterFamilyNeighborhood A)) ∧
              (∀ i : Fin 3, ∀ D : Finset Square, PlanarInnerSupportFootprint P H D →
                Set.InjOn (QuotientAddGroup.mk :
                  Square → AxisSquareTorus n Θ₁ Θ₂ i)
                  (nbhd2 (D : Set Square))) ∧
              (∀ v ∈ planarOuterUpdatedNormalX₂Dots P H,
                ∀ w ∈ planarOuterUpdatedNormalX₂Dots P H,
                  max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| ≤
                    100 * (1 + planarPatternDiagonalDiameter P)) ∧
              (∀ v ∈ planarOuterUpdatedNormalX₂Dots P H,
                ∀ w ∈ planarOuterUpdatedNormalX₂Dots P H,
                  max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| <
                    c * (n : ℝ) / 10) := by
  obtain ⟨c, hc, hc1, hlow⟩ := compactPositiveSlopes_bothLower K hK
  let η := min (1 / 100 : ℝ) (c / 10000)
  let n₀ := Nat.ceil (2000 / c) + 10
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη100 : η ≤ (1 : ℝ) / 100 := min_le_left _ _
  have hηc : η ≤ c / 10000 := min_le_right _ _
  have hn₀ : 2000 / c ≤ (n₀ : ℝ) := by
    dsimp [n₀]
    exact (Nat.le_ceil _).trans (by norm_num)
  refine ⟨η, hη, n₀, c, hc, hc1, hlow, ?_⟩
  intro n Θ₁ Θ₂ hn hΘ φ P hsmall A hA hfoot
  dsimp
  let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
  have hnR : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hN : 2000 / c ≤ (n : ℝ) := by
    have hn' : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hn₀.trans hn'
  have hcn : 2000 ≤ c * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hN (le_of_lt hc)
    have heq : (2000 / c) * c = 2000 := by field_simp [ne_of_gt hc]
    nlinarith
  have hslope := hlow _ hΘ
  have hθ₁ : c * (n : ℝ) ≤ (Θ₁ : ℝ) :=
    (le_div_iff₀ hnR).mp hslope.1
  have hθ₂ : c * (n : ℝ) ≤ (Θ₂ : ℝ) :=
    (le_div_iff₀ hnR).mp hslope.2
  have hlift : (planarPatternLiftDiameter P : ℝ) ≤
      15 * η * (n : ℝ) + 2 := by
    calc
      _ ≤ 15 * planarPatternDiagonalDiameter P + 2 :=
        planarPatternLiftDiameter_sourceBound P
      _ ≤ 15 * η * (n : ℝ) + 2 := by nlinarith [hsmall]
  have hηn : η * (n : ℝ) ≤ c * (n : ℝ) / 10000 := by
    have h := mul_le_mul_of_nonneg_right hηc (le_of_lt hnR)
    nlinarith [h]
  have hboxWidth (r : ℕ) (hr : r ≤ 3) :
      (planarPatternLiftDiameter P : ℝ) + 2 * r < c * (n : ℝ) := by
    have hrR : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    nlinarith [hlift, hηn, hcn]
  have hupdatedBox : ∀ x ∈ planarOuterPatternUpdate P H,
      InEnlargedPlanarPatternBox P 3 x := by
    have hconf := sosSmallLocality_outerConfinement P A hA hfoot
    dsimp at hconf
    intro x hx
    rcases hx with ⟨q, hq, rfl, hretained⟩ | ⟨i, hface, hnot⟩
    · intro j
      exact ⟨by have := planarPatternMin_le P q hq j; omega,
        by have := planarPattern_le_max P q hq j; omega⟩
    · exact hconf.2.1 x i hface hnot
  have hpatternInject : Set.InjOn (QuotientAddGroup.mk :
      Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      {x | InEnlargedPlanarPatternBox P 3 x} := by
    apply physicalCubeQuotient_injOn_of_coordinate_width n Θ₁ Θ₂ _
    intro x hx y hy i
    have hxi := hx i
    have hyi := hy i
    have hwidth := planarPatternCoordinateWidth P i
    have habs : |cubeCoord x i - cubeCoord y i| ≤
        (planarPatternLiftDiameter P : ℤ) + 6 := by
      rw [abs_le]
      constructor <;> omega
    have habs' : |(cubeCoord x i : ℝ) - (cubeCoord y i : ℝ)| ≤
        (planarPatternLiftDiameter P : ℝ) + 6 := by exact_mod_cast habs
    exact habs'.trans_lt (by
      have hbox := hboxWidth 3 (by norm_num)
      have hcN : c * (n : ℝ) ≤ (n : ℝ) := by nlinarith [hc1]
      have hbox' := hbox.trans_le hcN
      norm_num at hbox' ⊢
      exact hbox')
  have hDnonneg := planarPatternDiagonalDiameter_nonneg P
  have h6D : 6 * planarPatternDiagonalDiameter P < (n : ℕ) := by
    nlinarith [hsmall, hη100]
  have hdiagInject : Set.InjOn (flatTorusProjection n Θ₁ Θ₂)
      (planarPatternFaceCenters P) := by
    obtain ⟨q₀, hq₀⟩ := P.nonempty
    let center := diagonalCoordinates (planarPlaquetteFaceCenter q₀)
    have hinj := flatTorus_injectiveOn_ball n Θ₁ Θ₂ center
      (planarPatternDiagonalDiameter P) h6D
    intro x hx y hy hxy
    obtain ⟨qx, hqx, rfl⟩ := hx
    obtain ⟨qy, hqy, rfl⟩ := hy
    have hx0 := planarPlaquetteDistance_le_patternDiameter P qx q₀ hqx hq₀
    have hy0 := planarPlaquetteDistance_le_patternDiameter P qy q₀ hqy hq₀
    have hx' : periodDistance true
        (diagonalCoordinates (planarPlaquetteFaceCenter qx)) center ≤
          planarPatternDiagonalDiameter P := by simpa [center] using hx0
    have hy' : periodDistance true
        (diagonalCoordinates (planarPlaquetteFaceCenter qy)) center ≤
          planarPatternDiagonalDiameter P := by simpa [center] using hy0
    exact hinj hx' hy' hxy
  have hshort : ∀ i : Fin 3, ∀ v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range, v ≠ 0 →
      c * (n : ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)| := by
    intro i v hv hne
    exact axisPeriod_lower_bound n Θ₁ Θ₂ i c hc hc1 hθ₁ hθ₂ hv hne
  have houterSubset := planarOuterFamilyNeighborhood_subset_box P A hfoot
  have houterInject : ∀ i : Fin 3, Set.InjOn (QuotientAddGroup.mk :
      Square → AxisSquareTorus n Θ₁ Θ₂ i)
      (planarOuterFamilyNeighborhood A) := by
    intro i
    apply axisQuotient_injOn_of_width n Θ₁ Θ₂ i c (hshort i) _
    intro x hx y hy
    exact (planarPatternAxisBox_width P 2 0 (houterSubset hx) (houterSubset hy)).trans_lt
      (by simpa using hboxWidth 0 (by omega))
  have hupdatedSubset := planarOuterUpdatedNormalX₂Dots_subset_box P A hA hfoot
  have hinnerInject : ∀ i : Fin 3, ∀ D : Finset Square,
      PlanarInnerSupportFootprint P H D →
      Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
        (nbhd2 (D : Set Square)) := by
    intro i D hD
    have hsub : nbhd2 (D : Set Square) ⊆ planarPatternAxisBox P 1 3 := by
      intro v hv
      exact hupdatedSubset (hD v hv)
    apply axisQuotient_injOn_of_width n Θ₁ Θ₂ i c (hshort i) _
    intro x hx y hy
    exact (planarPatternAxisBox_width P 1 3 (hsub hx) (hsub hy)).trans_lt
      (by simpa using hboxWidth 3 (by norm_num))
  have hdotDiameter : ∀ v ∈ planarOuterUpdatedNormalX₂Dots P H,
      ∀ w ∈ planarOuterUpdatedNormalX₂Dots P H,
        max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| ≤
          100 * (1 + planarPatternDiagonalDiameter P) := by
    intro v hv w hw
    rcases hv with ⟨x, hx, hface, rfl⟩
    rcases hw with ⟨y, hy, hface', rfl⟩
    have hbound := (sosSmallLocality_outerConfinement P A hA hfoot).2.2
    have hdist := hbound x hx y hy
    have hreal : (planarCubeLiftDistance x y : ℝ) ≤
        100 * (1 + planarPatternDiagonalDiameter P) := hdist
    have h₁ : |((x.1 : ℝ) - (y.1 : ℝ))| ≤
        (planarCubeLiftDistance x y : ℝ) := by
      unfold planarCubeLiftDistance
      simp only [Nat.cast_max]
      have hz : (Int.natAbs (x.1 - y.1) : ℝ) = |(x.1 : ℝ) - (y.1 : ℝ)| := by
        have hh : (Int.natAbs (x.1 - y.1) : ℤ) = |x.1 - y.1| := Int.natCast_natAbs _
        have hh' := congrArg (fun z : ℤ => (z : ℝ)) hh
        simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using hh'
      rw [hz]
      exact le_max_left _ _
    have h₂ : |((x.2.2 : ℝ) - (y.2.2 : ℝ))| ≤
        (planarCubeLiftDistance x y : ℝ) := by
      unfold planarCubeLiftDistance
      simp only [Nat.cast_max]
      have hz : (Int.natAbs (x.2.2 - y.2.2) : ℝ) = |(x.2.2 : ℝ) - (y.2.2 : ℝ)| := by
        have hh : (Int.natAbs (x.2.2 - y.2.2) : ℤ) = |x.2.2 - y.2.2| := Int.natCast_natAbs _
        have hh' := congrArg (fun z : ℤ => (z : ℝ)) hh
        simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using hh'
      rw [hz]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    simpa [axisPlanePoint] using max_le_iff.mpr ⟨h₁.trans hreal, h₂.trans hreal⟩
  have hdotSmall : ∀ v ∈ planarOuterUpdatedNormalX₂Dots P H,
      ∀ w ∈ planarOuterUpdatedNormalX₂Dots P H,
        max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| < c * (n : ℝ) / 10 := by
    intro v hv w hw
    have hb := hdotDiameter v hv w hw
    have hηn' : 100 * η * (n : ℝ) ≤ c * (n : ℝ) / 100 := by nlinarith [hηn]
    have hbound : 100 * (1 + planarPatternDiagonalDiameter P) < c * (n : ℝ) / 10 := by
      nlinarith [hsmall, hηn', hcn]
    exact hb.trans_lt hbound
  exact ⟨hupdatedBox, hpatternInject, hdiagInject, houterInject,
    hinnerInject, hdotDiameter, hdotSmall⟩

/- Statement — `lem:sos-small-locality#choose-eta`

Lean statement verbatim:
```lean
theorem sosSmallLocality_chooseEta (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∃ c: ℝ, 0 < c ∧ c ≤ 1 ∧ (∀ p ∈ K, c ≤ p.1 ∧ c ≤ p.2) ∧
 ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ n → (((Θ₁ : ℕ): ℝ) / (n: ℕ), ((Θ₂ : ℕ): ℝ) / (n: ℕ)) ∈ K →
 ∀ φ : Cube → Bool, ∀ P: PlanarSurfacePattern φ,
 planarPatternDiagonalDiameter P ≤ η * (n: ℕ) →
 ∀ A: Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)), PlanarOuterFamilySeparated A →
 (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support: Set Square)) ⊆ P.faces) →
 let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
 (∀ x ∈ planarOuterPatternUpdate P H, InEnlargedPlanarPatternBox P 3 x) ∧
 (Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 {x | InEnlargedPlanarPatternBox P 3 x}) ∧
 (Set.InjOn (flatTorusProjection n Θ₁ Θ₂) (planarPatternFaceCenters P)) ∧
 (∀ i: Fin 3, Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i)
 (planarOuterFamilyNeighborhood A)) ∧
 (∀ i: Fin 3, ∀ D: Finset Square, PlanarInnerSupportFootprint P H D →
 Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) (nbhd2 (D: Set Square))) ∧
 (∀ v ∈ planarOuterUpdatedNormalX₂Dots P H, ∀ w ∈ planarOuterUpdatedNormalX₂Dots P H,
 max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| ≤
 100 * (1 + planarPatternDiagonalDiameter P)) ∧
 (∀ v ∈ planarOuterUpdatedNormalX₂Dots P H, ∀ w ∈ planarOuterUpdatedNormalX₂Dots P H,
 max |((v.1 : ℝ) - (w.1 : ℝ))| |((v.2 : ℝ) - (w.2 : ℝ))| < c * (n: ℝ) / 10)
```

* Source pattern hypothesis and smallness: the finite connected lift `P` and `planarPatternDiagonalDiameter P ≤ η * n`.
* Source uniform choice and large-size quantifier: `η`, then `n₀`, then all `n ≥ n₀`; this threshold is authorized.
* Compact-slope uniformity: `∀ p ∈ K, c ≤ p.1 ∧ c ≤ p.2`.
* Outer-candidate hypotheses and combined surface: `A`, `PlanarOuterFamilySeparated A`, `hfoot`, and `H`.
* Embedding conclusions: the radius-three physical-coordinate box, physical cube and diagonal torus injections, and outer-neighborhood and inner-footprint quotient injections for every physical axis `i: Fin 3`.
* Dot-box conclusions: diameter `≤ 100 * (1 + diam P)` and strict bound `< c * n / 10`, giving the one-tenth shortest direction-1 period condition.
-/

end TiltedIsing.Impl.Sos

end

