-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusLift
public import TiltedIsing.Impl.Lozenge.GeometryMeasure
import TiltedIsing.Impl.Lozenge.GeometryConnected
import TiltedIsing.Impl.Lozenge.TorusLocality
import TiltedIsing.Impl.Lozenge.TorusSetting

/-!
# The diagonal graph of a plane lozenge tiling

The lift geometry step in the proof of Lemma 6.5 [`lem:positive-density-proper-lift`].  A plane
lozenge tiling is represented by the existing perfect honeycomb matching with
trivial period subgroup.  The normalization translates its stepped surface by
the common half-cell vertex `(1/2,1/2,1/2)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- A point on the cube face with diagonal projection `t`; its normal coordinate
is fixed by the face equation. -/
noncomputable def diagonalFacePoint (c : ℤ × ℤ × ℤ) (i : Fin 3)
    (t : DiagonalPoint) : Fin 3 → ℝ :=
  let z := if i = 0 then (cubeCoord c 0 : ℝ) + 1/2 - t.1
    else if i = 1 then (cubeCoord c 1 : ℝ) + 1/2 - t.2
    else (cubeCoord c 2 : ℝ) + 1/2
  ![t.1 + z, t.2 + z, z]

@[simp] theorem diagonalFacePoint_projection (c : ℤ × ℤ × ℤ) (i : Fin 3)
    (t : DiagonalPoint) :
    diagonalCoordinates (diagonalFacePoint c i t) = t := by
  fin_cases i <;> simp [diagonalFacePoint, diagonalCoordinates] <;> ring

/-- The canonical face height after centering the lifted vertex at the origin.
Its three cases are precisely the source gradients `(-1,0)`, `(0,-1)`, and
`(0,0)`. -/
def diagonalFaceHeight (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (t : DiagonalPoint) : ℝ :=
  let h := matchingHeight M p
  let i := M.val (blackVertex p)
  if i = 0 then ((p.1 + h : ℤ) : ℝ) - t.1
  else if i = 1 then ((p.2 + h : ℤ) : ℝ) - t.2
  else (h : ℝ)

/-- The full graph in the diagonal chart, `L(t)=(t₁+f(t),t₂+f(t),f(t))`.
Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
def diagonalGraphLift (f : DiagonalPoint → ℝ) (t : DiagonalPoint) : Fin 3 → ℝ :=
  ![t.1 + f t, t.2 + f t, f t]

/-- The half-cell centered version of the matching's real stepped boundary. -/
def centeredMatchingSurface
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) : Set (Fin 3 → ℝ) :=
  (fun x i => x i - 1/2) '' {x | OnSteppedSurface (matchingSurface M) x}

private theorem diagonalFacePoint_mem_black (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (t : DiagonalPoint)
    (ht : t ∈ triangleRegion (blackVertex p)) :
    ∃ x, OnCubeFace (matchingFaceCube M p) (M.val (blackVertex p)) x ∧
      diagonalCoordinates x = t := by
  rcases (mem_triangleRegion_iff (blackVertex p) t).mp ht with ⟨a,b,c,d,e⟩
  have ha : (p.1 : ℝ) ≤ t.1 := by simpa [blackVertex] using a
  have hb : t.1 ≤ (p.1 : ℝ) + 1 := by simpa [blackVertex] using b
  have hc0 : (p.2 : ℝ) ≤ t.2 := by simpa [blackVertex] using c
  have hd : t.2 ≤ (p.2 : ℝ) + 1 := by simpa [blackVertex] using d
  have he : t.2 - (p.2 : ℝ) ≤ t.1 - (p.1 : ℝ) := by
    simpa [blackVertex] using e
  let u := t.1 - (p.1 : ℝ)
  let v := t.2 - (p.2 : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr ha
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := sub_nonneg.mpr hc0
  have hv1 : v ≤ 1 := by dsimp [v]; linarith
  have hvu : v ≤ u := by simpa [u,v] using he
  have hor : M.val (blackVertex p) = 0 ∨ M.val (blackVertex p) = 1 ∨
      M.val (blackVertex p) = 2 := by omega
  rcases hor with hi0 | hi1 | hi2
  · let h := matchingHeight M p
    have hcube : matchingFaceCube M p = (p.1 + h, p.2 + h, h) := by
      simp [matchingFaceCube, matchingCube, h, hi0, unitVec]
    refine ⟨diagonalFacePoint (matchingFaceCube M p) 0 t, ?_, diagonalFacePoint_projection _ _ _⟩
    rw [hcube, hi0]
    simp only [OnCubeFace]
    constructor
    · simp [diagonalFacePoint, cubeCoord]
    · intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast <;> dsimp [u,v] at * <;> nlinarith [hvu]
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast <;> dsimp [u,v] at * <;> nlinarith [hu0, hu1]
  · let h := matchingHeight M p
    have hcube : matchingFaceCube M p = (p.1 + h + 1, p.2 + h, h) := by
      simp [matchingFaceCube, matchingCube, h, hi1, unitVec]
    refine ⟨diagonalFacePoint (matchingFaceCube M p) 1 t, ?_, diagonalFacePoint_projection _ _ _⟩
    rw [hcube, hi1]
    simp only [OnCubeFace]
    constructor
    · simp [diagonalFacePoint, cubeCoord]
    · intro k hk
      fin_cases k
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast <;> dsimp [u,v] at * <;> nlinarith [hvu]
      · exact (hk rfl).elim
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast <;> dsimp [u,v] at * <;> nlinarith [hv0, hv1]
  · let h := matchingHeight M p
    have hcube : matchingFaceCube M p = (p.1 + h + 1, p.2 + h + 1, h) := by
      simp [matchingFaceCube, matchingCube, h, hi2, unitVec]
    refine ⟨diagonalFacePoint (matchingFaceCube M p) 2 t, ?_, diagonalFacePoint_projection _ _ _⟩
    rw [hcube, hi2]
    simp only [OnCubeFace]
    constructor
    · simp [diagonalFacePoint, cubeCoord]
    · intro k hk
      fin_cases k
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast <;> dsimp [u,v] at * <;> nlinarith [hu0, hu1]
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast <;> dsimp [u,v] at * <;> nlinarith [hv0, hv1]
      · exact (hk rfl).elim

private theorem diagonalFacePoint_mem_white
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (i : Fin 3) (t : DiagonalPoint)
    (hi : M.val (blackVertex p) = i)
    (ht : t ∈ triangleRegion (whiteVertex (honeycombNeighborCoord p i))) :
    ∃ x, OnCubeFace (matchingFaceCube M p) i x ∧ diagonalCoordinates x = t := by
  have hor : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hor with rfl | rfl | rfl
  · have ht' := (mem_triangleRegion_iff (whiteVertex (p - (0, 1))) t).mp ht
    rcases ht' with ⟨a,b,c,d,e⟩
    have ha : (p.1 : ℝ) ≤ t.1 := by simpa [whiteVertex] using a
    have hb : t.1 ≤ (p.1 : ℝ) + 1 := by simpa [whiteVertex] using b
    have hc : ((p.2 - 1 : ℤ) : ℝ) ≤ t.2 := by simpa [whiteVertex] using c
    have hd : t.2 ≤ ((p.2 - 1 : ℤ) : ℝ) + 1 := by simpa [whiteVertex] using d
    have he : t.1 - ((p.1 : ℝ)) ≤ t.2 - ((p.2 - 1 : ℤ) : ℝ) := by
      simpa [whiteVertex] using e
    let u := t.1 - (p.1 : ℝ)
    let v := t.2 - ((p.2 - 1 : ℤ) : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr ha
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := sub_nonneg.mpr hc
    have hv1 : v ≤ 1 := by dsimp [v]; linarith
    have huv : u ≤ v := by simpa [u,v] using he
    have hcube : matchingFaceCube M p = (p.1 + matchingHeight M p,
        p.2 + matchingHeight M p, matchingHeight M p) := by
      simpa [matchingFaceCube, matchingCube, hi, unitVec]
    refine ⟨diagonalFacePoint (matchingFaceCube M p) 0 t, ?_, diagonalFacePoint_projection _ _ _⟩
    rw [hcube]
    simp only [OnCubeFace]
    constructor
    · simp [diagonalFacePoint, cubeCoord]
    · intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast at * <;> dsimp [u,v] at * <;> nlinarith [huv]
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast at * <;> dsimp [u,v] at * <;> nlinarith [hu0,hu1]
  · have ht' := (mem_triangleRegion_iff (whiteVertex (p + (1, 0))) t).mp ht
    rcases ht' with ⟨a,b,c,d,e⟩
    have ha : ((p.1 + 1 : ℤ) : ℝ) ≤ t.1 := by simpa [whiteVertex] using a
    have hb : t.1 ≤ ((p.1 + 1 : ℤ) : ℝ) + 1 := by simpa [whiteVertex] using b
    have hc : (p.2 : ℝ) ≤ t.2 := by simpa [whiteVertex] using c
    have hd : t.2 ≤ (p.2 : ℝ) + 1 := by simpa [whiteVertex] using d
    have he : t.1 - ((p.1 + 1 : ℤ) : ℝ) ≤ t.2 - (p.2 : ℝ) := by
      simpa [whiteVertex] using e
    let u := t.1 - ((p.1 + 1 : ℤ) : ℝ)
    let v := t.2 - (p.2 : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr ha
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := sub_nonneg.mpr hc
    have hv1 : v ≤ 1 := by dsimp [v]; linarith
    have huv : u ≤ v := by simpa [u,v] using he
    have hcube : matchingFaceCube M p = (p.1 + matchingHeight M p + 1,
        p.2 + matchingHeight M p, matchingHeight M p) := by
      simpa [matchingFaceCube, matchingCube, hi, unitVec]
    refine ⟨diagonalFacePoint (matchingFaceCube M p) 1 t, ?_, diagonalFacePoint_projection _ _ _⟩
    rw [hcube]
    simp only [OnCubeFace]
    constructor
    · simp [diagonalFacePoint, cubeCoord]
    · intro k hk
      fin_cases k
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast at * <;> dsimp [u,v] at * <;> nlinarith [huv]
      · exact (hk rfl).elim
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast at * <;> dsimp [u,v] at * <;> nlinarith [hv0,hv1]
  · have ht' := (mem_triangleRegion_iff (whiteVertex p) t).mp ht
    rcases ht' with ⟨a,b,c,d,e⟩
    have ha : (p.1 : ℝ) ≤ t.1 := by simpa [whiteVertex] using a
    have hb : t.1 ≤ (p.1 : ℝ) + 1 := by simpa [whiteVertex] using b
    have hc : (p.2 : ℝ) ≤ t.2 := by simpa [whiteVertex] using c
    have hd : t.2 ≤ (p.2 : ℝ) + 1 := by simpa [whiteVertex] using d
    have he : t.1 - (p.1 : ℝ) ≤ t.2 - (p.2 : ℝ) := by
      simpa [whiteVertex] using e
    let u := t.1 - (p.1 : ℝ)
    let v := t.2 - (p.2 : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr ha
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := sub_nonneg.mpr hc
    have hv1 : v ≤ 1 := by dsimp [v]; linarith
    have huv : u ≤ v := by simpa [u,v] using he
    have hcube : matchingFaceCube M p = (p.1 + matchingHeight M p + 1,
        p.2 + matchingHeight M p + 1, matchingHeight M p) := by
      simpa [matchingFaceCube, matchingCube, hi, unitVec]
    refine ⟨diagonalFacePoint (matchingFaceCube M p) 2 t, ?_, diagonalFacePoint_projection _ _ _⟩
    rw [hcube]
    simp only [OnCubeFace]
    constructor
    · simp [diagonalFacePoint, cubeCoord]
    · intro k hk
      fin_cases k
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast at * <;> dsimp [u,v] at * <;> nlinarith [hu0,hu1]
      · simp only [diagonalFacePoint, cubeCoord]
        rw [abs_le]
        constructor <;> push_cast at * <;> dsimp [u,v] at * <;> nlinarith [hv0,hv1]
      · exact (hk rfl).elim

/-- Every diagonal point has a point on the canonical stepped boundary above it.
The plane tiling covers the diagonal chart by its matched lozenges. -/
theorem diagonalSurface_projection_surjective
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) (t : DiagonalPoint) :
    ∃ x, OnSteppedSurface (matchingSurface M) x ∧ diagonalCoordinates x = t := by
  obtain ⟨v, hv⟩ := exists_mem_triangleRegion t
  rcases v with ⟨p, b⟩
  cases b with
  | false =>
    let i := M.val (whiteVertex p)
    let q := honeycombWhiteNeighborCoord p i
    have hi : M.val (blackVertex q) = i := by
      have he := M.choice_neighbor_iff (whiteVertex p) i
      simpa [lozengeNeighbor, whiteVertex, q] using he.mpr rfl
    have hor : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hwhite : honeycombNeighborCoord q i = p := by
      rcases hor with hi0 | hi1 | hi2
      · simp [q, hi0, honeycombWhiteNeighborCoord, honeycombNeighborCoord]
      · simp [q, hi1, honeycombWhiteNeighborCoord, honeycombNeighborCoord]
      · simp [q, hi2, honeycombWhiteNeighborCoord, honeycombNeighborCoord]
    have hv' : t ∈ triangleRegion (whiteVertex (honeycombNeighborCoord q i)) := by
      simpa [whiteVertex, hwhite] using hv
    obtain ⟨x, hx, hxt⟩ := diagonalFacePoint_mem_white M q i t hi hv'
    exact ⟨x, ⟨matchingFaceCube M q, i,
      (by simpa [hi] using matchingFaceCube_surface M q), hx⟩, hxt⟩
  | true =>
    obtain ⟨x, hx, hxt⟩ := diagonalFacePoint_mem_black M p t (by simpa [blackVertex] using hv)
    exact ⟨x, ⟨matchingFaceCube M p, M.val (blackVertex p),
      matchingFaceCube_surface M p, hx⟩, hxt⟩

/-- The normalized lift point over a diagonal coordinate. -/
noncomputable def diagonalSurfacePoint
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) (t : DiagonalPoint) : Fin 3 → ℝ :=
  Classical.choose (diagonalSurface_projection_surjective M t)

theorem diagonalSurfacePoint_spec
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) (t : DiagonalPoint) :
    OnSteppedSurface (matchingSurface M) (diagonalSurfacePoint M t) ∧
      diagonalCoordinates (diagonalSurfacePoint M t) = t :=
  Classical.choose_spec (diagonalSurface_projection_surjective M t)

/-- The height function of the centered stepped boundary. -/
noncomputable def diagonalLiftHeight
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) (t : DiagonalPoint) : ℝ :=
  diagonalSurfacePoint M t 2 - 1/2

/-- Translation by the selected diagonal vertex gives the source graph parametrization. -/
theorem diagonalLiftPoint_eq_graph
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) (t : DiagonalPoint) :
    (fun i => diagonalSurfacePoint M t i - 1/2) = diagonalGraphLift (diagonalLiftHeight M) t := by
  have ht := (diagonalSurfacePoint_spec M t).2
  have ht0 : diagonalSurfacePoint M t 0 - diagonalSurfacePoint M t 2 = t.1 :=
    congrArg Prod.fst ht
  have ht1 : diagonalSurfacePoint M t 1 - diagonalSurfacePoint M t 2 = t.2 :=
    congrArg Prod.snd ht
  funext i
  fin_cases i
  · simp [diagonalGraphLift, diagonalLiftHeight]
    linarith
  · simp [diagonalGraphLift, diagonalLiftHeight]
    linarith
  · simp [diagonalGraphLift, diagonalLiftHeight]

private theorem diagonalLiftHeight_lipschitz
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) (t s : DiagonalPoint) :
    |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤ 15 * periodDistance true t s := by
  have ht := (diagonalSurfacePoint_spec M t).1
  have hs := (diagonalSurfacePoint_spec M s).1
  have hl := steppedSurface_lipschitz (matchingSurface_monotone M) ht hs
  rw [(diagonalSurfacePoint_spec M t).2, (diagonalSurfacePoint_spec M s).2] at hl
  have hcoord : |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| ≤
      ∑ i : Fin 3, |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i| :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 3 => |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hheight : |diagonalLiftHeight M t - diagonalLiftHeight M s| =
      |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| := by
    simp [diagonalLiftHeight]
  rw [hheight]
  exact hcoord.trans hl

private theorem diagonalFaceHeight_eq_of_face
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (i : Fin 3) (y : Fin 3 → ℝ) (t : DiagonalPoint)
    (hi : M.val (blackVertex p) = i)
    (hsurf : IsSurfacePlaquette (matchingSurface M) (matchingFaceCube M p) i)
    (hy : OnCubeFace (matchingFaceCube M p) i y)
    (hyt : diagonalCoordinates y = t) :
    diagonalLiftHeight M t = diagonalFaceHeight M p t := by
  have hx := diagonalSurfacePoint_spec M t
  have hxy := steppedSurface_projection_injective (matchingSurface_monotone M) hx.1
    ⟨matchingFaceCube M p, i, hsurf, hy⟩ (hx.2.trans hyt.symm)
  have hproj0 := congrArg Prod.fst hyt
  have hproj1 := congrArg Prod.snd hyt
  change y 0 - y 2 = t.1 at hproj0
  change y 1 - y 2 = t.2 at hproj1
  unfold diagonalLiftHeight
  rw [hxy]
  fin_cases i
  · have hi0 : M.val (blackVertex p) = 0 := by simpa using hi
    have hnorm : y 0 = ((p.1 + matchingHeight M p : ℤ) : ℝ) + 1/2 := by
      simpa [matchingFaceCube, matchingCube, hi0, cubeCoord, unitVec] using hy.1
    have hcalc : y 2 - (1/2 : ℝ) = (p.1 : ℝ) + (matchingHeight M p : ℝ) - t.1 := by
      calc
        y 2 - (1/2 : ℝ) = y 0 - t.1 - 1/2 := by linarith
        _ = ((p.1 + matchingHeight M p : ℤ) : ℝ) + 1/2 - t.1 - 1/2 := by rw [hnorm]
        _ = (p.1 : ℝ) + (matchingHeight M p : ℝ) - t.1 := by push_cast; ring_nf
    simpa [diagonalFaceHeight, hi0] using hcalc
  · have hi1 : M.val (blackVertex p) = 1 := by simpa using hi
    have hnorm : y 1 = ((p.2 + matchingHeight M p : ℤ) : ℝ) + 1/2 := by
      simpa [matchingFaceCube, matchingCube, hi1, cubeCoord, unitVec] using hy.1
    have hcalc : y 2 - (1/2 : ℝ) = (p.2 : ℝ) + (matchingHeight M p : ℝ) - t.2 := by
      calc
        y 2 - (1/2 : ℝ) = y 1 - t.2 - 1/2 := by linarith
        _ = ((p.2 + matchingHeight M p : ℤ) : ℝ) + 1/2 - t.2 - 1/2 := by rw [hnorm]
        _ = (p.2 : ℝ) + (matchingHeight M p : ℝ) - t.2 := by push_cast; ring_nf
    simpa [diagonalFaceHeight, hi1] using hcalc
  · have hi2 : M.val (blackVertex p) = 2 := by simpa using hi
    have hnorm : y 2 = (matchingHeight M p : ℝ) + 1/2 := by
      simpa [matchingFaceCube, matchingCube, hi2, cubeCoord, unitVec] using hy.1
    have hcalc : y 2 - (1/2 : ℝ) = (matchingHeight M p : ℝ) := by rw [hnorm]; ring
    simpa [diagonalFaceHeight, hi2] using hcalc

/-- On a black triangle, the canonical lift agrees with the face height
selected by the matching at its black endpoint. -/
theorem diagonalFaceHeight_eq_on_black
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (t : DiagonalPoint)
    (ht : t ∈ triangleRegion (blackVertex p)) :
    diagonalLiftHeight M t = diagonalFaceHeight M p t := by
  obtain ⟨y, hy, hyt⟩ := diagonalFacePoint_mem_black M p t ht
  have hx := diagonalSurfacePoint_spec M t
  have hxy := steppedSurface_projection_injective (matchingSurface_monotone M) hx.1
    ⟨matchingFaceCube M p, M.val (blackVertex p), matchingFaceCube_surface M p, hy⟩
    (hx.2.trans hyt.symm)
  exact diagonalFaceHeight_eq_of_face M p (M.val (blackVertex p)) y t rfl
    (matchingFaceCube_surface M p) hy hyt

/-- On a white triangle incident to a matching face, the canonical lift agrees
with that face's affine height. -/
theorem diagonalFaceHeight_eq_on_white
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (i : Fin 3) (t : DiagonalPoint)
    (hi : M.val (blackVertex p) = i)
    (ht : t ∈ triangleRegion (whiteVertex (honeycombNeighborCoord p i))) :
    diagonalLiftHeight M t = diagonalFaceHeight M p t := by
  obtain ⟨y, hy, hyt⟩ := diagonalFacePoint_mem_white M p i t hi ht
  have hx := diagonalSurfacePoint_spec M t
  have hsurf : IsSurfacePlaquette (matchingSurface M) (matchingFaceCube M p) i := by
    rw [← hi]
    exact matchingFaceCube_surface M p
  exact diagonalFaceHeight_eq_of_face M p i y t hi hsurf hy hyt

/-- On the lozenge matched to the black triangle at `p`, the height is the affine
function dictated by the corresponding cube face. -/
private theorem diagonalLiftHeight_affine_on_tile
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (p : HexCoord) (t : DiagonalPoint)
    (ht : t ∈ lozengeRegion (blackVertex p, M.mate (blackVertex p))) :
    diagonalLiftHeight M t = diagonalFaceHeight M p t := by
  let i := M.val (blackVertex p)
  have he : M.mate (blackVertex p) =
      whiteVertex (honeycombNeighborCoord p i) := rfl
  rw [he] at ht
  change t ∈ triangleRegion (blackVertex p) ∪
    triangleRegion (whiteVertex (honeycombNeighborCoord p i)) at ht
  rcases ht with ht | ht
  · exact diagonalFaceHeight_eq_on_black M p t ht
  · exact diagonalFaceHeight_eq_on_white M p i t rfl ht

private theorem diagonalSurfacePoint_zero
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) :
    diagonalSurfacePoint M (0, 0) = fun _ => (1/2 : ℝ) := by
  have hy : OnSteppedSurface (matchingSurface M) (fun _ => (1/2 : ℝ)) := by
    have h0 : matchingHeight M 0 = 0 := matchingHeight_zero M
    have hface : OnCubeFace (matchingFaceCube M 0) (M.val (blackVertex 0))
        (fun _ => (1/2 : ℝ)) := by
      have hor : M.val (blackVertex 0) = 0 ∨ M.val (blackVertex 0) = 1 ∨
          M.val (blackVertex 0) = 2 := by omega
      rcases hor with h | h | h
      · have hc : matchingFaceCube M 0 = (0, 0, 0) := by
          simp [matchingFaceCube, matchingCube, h0, h, unitVec]
        rw [hc, h]
        unfold OnCubeFace
        constructor
        · norm_num [cubeCoord]
        · intro k hk
          fin_cases k
          · exact (hk rfl).elim
          · norm_num [cubeCoord]
          · norm_num [cubeCoord]
      · have hc : matchingFaceCube M 0 = (1, 0, 0) := by
          simp [matchingFaceCube, matchingCube, h0, h, unitVec]
        rw [hc, h]
        unfold OnCubeFace
        constructor
        · norm_num [cubeCoord]
        · intro k hk
          fin_cases k
          · norm_num [cubeCoord]
          · exact (hk rfl).elim
          · norm_num [cubeCoord]
      · have hc : matchingFaceCube M 0 = (1, 1, 0) := by
          simp [matchingFaceCube, matchingCube, h0, h, unitVec]
        rw [hc, h]
        unfold OnCubeFace
        constructor
        · norm_num [cubeCoord]
        · intro k hk
          fin_cases k
          · norm_num [cubeCoord]
          · norm_num [cubeCoord]
          · exact (hk rfl).elim
    exact ⟨matchingFaceCube M 0, M.val (blackVertex 0), matchingFaceCube_surface M 0, hface⟩
  have hp : diagonalCoordinates (fun _ => (1/2 : ℝ)) = (0, 0) := by
    ext <;> simp [diagonalCoordinates]
  exact steppedSurface_projection_injective (matchingSurface_monotone M)
    (diagonalSurfacePoint_spec M (0,0)).1 hy
    ((diagonalSurfacePoint_spec M (0,0)).2.trans hp.symm)

private theorem periodDistance_eq_chartDist (t s : DiagonalPoint) :
    periodDistance true t s = dist (diagonalEuclidean t) (diagonalEuclidean s) := by
  change Real.sqrt (triangularDistanceSq t s) = dist (diagonalEuclidean t) (diagonalEuclidean s)
  rw [← diagonalEuclidean_dist_sq]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]

private theorem diagonalLiftHeight_chart_lipschitz
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) :
    LipschitzWith 15 (fun z : GeometryPlane =>
      diagonalLiftHeight M (diagonalEuclideanEquiv.symm z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := diagonalLiftHeight_lipschitz M
    (diagonalEuclideanEquiv.symm x) (diagonalEuclideanEquiv.symm y)
  rw [periodDistance_eq_chartDist] at h
  have hx : diagonalEuclidean (diagonalEuclideanEquiv.symm x) = x := by
    simpa only [← diagonalEuclideanEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hy : diagonalEuclidean (diagonalEuclideanEquiv.symm y) = y := by
    simpa only [← diagonalEuclideanEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hx, hy] at h
  change |diagonalLiftHeight M (diagonalEuclideanEquiv.symm x) -
      diagonalLiftHeight M (diagonalEuclideanEquiv.symm y)| ≤ (15 : ℝ) * dist x y
  simpa using h

private theorem diagonalLiftHeight_continuous
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) :
    Continuous (diagonalLiftHeight M) := by
  let g : GeometryPlane → ℝ := fun z => diagonalLiftHeight M (diagonalEuclideanEquiv.symm z)
  have hg : LipschitzWith 15 g := by
    simpa [g] using diagonalLiftHeight_chart_lipschitz M
  have hcomp : Continuous (g ∘ diagonalEuclideanEquiv) := hg.continuous.comp
    diagonalEuclideanEquiv.continuous
  have heq : g ∘ diagonalEuclideanEquiv = diagonalLiftHeight M := by
    funext t
    exact congrArg (diagonalLiftHeight M) (diagonalEuclideanEquiv.left_inv t)
  rw [← heq]
  exact hcomp

/-- The plane lifted surface is the graph of a normalized, continuous and
universally Lipschitz height. Each matched lozenge has the source face gradient.
This is the `lem:positive-density-proper-lift#lift-geometry` step of
the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
theorem positive_density_proper_lift_lift_geometry
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) :
    ∃ f : DiagonalPoint → ℝ,
      f (0, 0) = 0 ∧
      centeredMatchingSurface M = Set.range (diagonalGraphLift f) ∧
      Continuous f ∧
      LipschitzWith 15 (fun z : GeometryPlane => f (diagonalEuclideanEquiv.symm z)) ∧
      (∀ p t, t ∈ lozengeRegion (blackVertex p, M.mate (blackVertex p)) →
        f t = diagonalFaceHeight M p t) := by
  refine ⟨diagonalLiftHeight M, ?_, ?_, diagonalLiftHeight_continuous M, ?_, ?_⟩
  · rw [diagonalLiftHeight, diagonalSurfacePoint_zero]
    norm_num
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      let t := diagonalCoordinates y
      have hpoint := diagonalSurfacePoint_spec M t
      have hxy := steppedSurface_projection_injective (matchingSurface_monotone M)
        hpoint.1 hy (hpoint.2.trans rfl)
      refine ⟨t, ?_⟩
      rw [← hxy]
      exact (diagonalLiftPoint_eq_graph M t).symm
    · rintro ⟨t, rfl⟩
      refine ⟨diagonalSurfacePoint M t, (diagonalSurfacePoint_spec M t).1, ?_⟩
      exact diagonalLiftPoint_eq_graph M t
  · exact diagonalLiftHeight_chart_lipschitz M
  · exact diagonalLiftHeight_affine_on_tile M

end TiltedIsing.Impl.Transfer

end

/-!
## `lem:positive-density-proper-lift#lift-geometry`

The target declaration is

```lean
theorem positive_density_proper_lift_lift_geometry
    (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)) :
    ∃ f : DiagonalPoint → ℝ,
      f (0, 0) = 0 ∧
      centeredMatchingSurface M = Set.range (diagonalGraphLift f) ∧
      Continuous f ∧
      LipschitzWith 15 (fun z : GeometryPlane => f (diagonalEuclideanEquiv.symm z)) ∧
      (∀ p t, t ∈ lozengeRegion (blackVertex p, M.mate (blackVertex p)) →
        f t = diagonalFaceHeight M p t)
```

- Source hypothesis (a lozenge tiling whose stepped-surface lift has one vertex fixed): the binder `M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)` is the whole-plane matching carrier; `matchingHeight_zero` anchors its lift at the origin, and `centeredMatchingSurface` fixes the common half-cell vertex.
- Quantifier: the statement holds for every tiling, so the outer binder `(M : ...)` is universal, followed by the choice `∃ f` for that tiling.
- Source diagonal coordinates `t=(x₁−x₃,x₂−x₃)`: points use `DiagonalPoint`, and `diagonalCoordinates` is the projection used to prove the range equality.
- Source normalization `f(0)=0`: the first conjunct.
- Source lifted-surface formula `L(t)=(t₁+f(t),t₂+f(t),f(t))`: the second conjunct identifies `centeredMatchingSurface` with the range of `diagonalGraphLift f`.
- Source continuity clause: the third conjunct `Continuous f`.
- Affinity of `f` on each lozenge (implicit in the face gradients in the proof): the final `∀ p t, ...` clause identifies `f` with `diagonalFaceHeight` throughout each matched lozenge.
- Source face-gradient clause for normals `x₁,x₂,x₃`: the three branches of `diagonalFaceHeight` have gradients `(-1,0)`, `(0,-1)`, and `(0,0)`.
- Source universal Lipschitz clause: the fourth conjunct is `LipschitzWith 15` in the orthonormal diagonal-plane chart; 15 is absolute.

Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/

