-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryBands

/-!
# Relating geometric tubes to midpoint windows

The triangular metric and closed lozenge regions are those of `GeometryPaths`.
This file supplies the bounded enlargement in the proof of Lemma 3.3 [`lem:straight-tube`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Each elementary triangle lies in its closed coordinate unit square. -/
theorem triangleRegion_subset_square (v : HexVertex) :
    triangleRegion v ⊆ Set.Icc (latticePoint v.1) (latticePoint v.1 + (1, 1)) := by
  apply convexHull_min _ (convex_Icc _ _)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · constructor
    · exact le_rfl
    · change _ ≤ _ ∧ _ ≤ _
      constructor <;> dsimp <;> linarith
  · cases h : v.2 <;> constructor <;>
      change _ ≤ _ ∧ _ ≤ _ <;> simp [h] <;> constructor <;> linarith
  · exact ⟨by change _ ≤ _ ∧ _ ≤ _; constructor <;> dsimp <;> linarith, le_rfl⟩

/-- Every point of a lozenge is within two units in each coordinate of its black anchor.
These coordinate bounds are independent of orientation. -/
theorem lozengeRegion_coordinate_bounds (p : HexCoord) (i : Fin 3) (x : DiagonalPoint)
    (hx : x ∈ lozengeRegion (blackVertex p, whiteVertex (honeycombNeighborCoord p i))) :
    |x.1 - (p.1 : ℝ)| ≤ 2 ∧ |x.2 - (p.2 : ℝ)| ≤ 2 := by
  rcases hx with hx | hx
  · have hb := triangleRegion_subset_square (blackVertex p) hx
    change ((p.1 : ℝ) ≤ x.1 ∧ (p.2 : ℝ) ≤ x.2) ∧
      (x.1 ≤ (p.1 : ℝ) + 1 ∧ x.2 ≤ (p.2 : ℝ) + 1) at hb
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2]
  · have hb := triangleRegion_subset_square (whiteVertex (honeycombNeighborCoord p i)) hx
    fin_cases i <;>
      simp [honeycombNeighborCoord, whiteVertex, latticePoint] at hb <;>
      constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2]

/-- The center of a lozenge is within two coordinate units of its black anchor. -/
theorem lozengeCenter_coordinate_bounds (p : HexCoord) (i : Fin 3) :
    |(lozengeCenter (blackVertex p, whiteVertex (honeycombNeighborCoord p i))).1 -
      (p.1 : ℝ)| ≤ 2 ∧
    |(lozengeCenter (blackVertex p, whiteVertex (honeycombNeighborCoord p i))).2 -
      (p.2 : ℝ)| ≤ 2 := by
  fin_cases i <;>
    simp [lozengeCenter, triangleCenter, latticePoint, blackVertex, whiteVertex,
      honeycombNeighborCoord, smul_eq_mul] <;> constructor <;>
    apply abs_le.mpr <;> constructor <;> linarith

/-- A triangular-metric ball gives a uniform bound in each lattice coordinate. -/
theorem triangularBall_coordinate_bounds {c x : DiagonalPoint} {R : ℝ}
    (hx : x ∈ triangularBall c R) : |x.1 - c.1| < 2 * R ∧ |x.2 - c.2| < 2 * R := by
  obtain ⟨hR, hx⟩ := hx
  change (2 / 3 : ℝ) * ((x.1 - c.1) ^ 2 - (x.1 - c.1) * (x.2 - c.2) +
    (x.2 - c.2) ^ 2) < R ^ 2 at hx
  constructor <;> apply abs_lt.mpr <;> constructor
  all_goals nlinarith [sq_nonneg (x.1 - c.1 - 2 * (x.2 - c.2)),
    sq_nonneg (x.2 - c.2 - 2 * (x.1 - c.1))]

/-- Passing from a black anchor to a common-edge midpoint index moves each coordinate at most
one integer unit. This includes both path directions and all three orientations. -/
theorem tileIncoming_coordinate_bounds (a : Fin 3) (d : Fin 2) (p : HexCoord) (i : Fin 3) :
    |(tileIncoming a d p i).1 - p.1| ≤ 1 ∧ |(tileIncoming a d p i).2 - p.2| ≤ 1 := by
  fin_cases a <;> fin_cases d <;> fin_cases i <;>
    norm_num [tileIncoming, midpointStep, rowForward, rowThirdOrientation,
      orientationOffset, honeycombNeighborCoord, abs_le]

/-- The integer time and level coordinates have norm at most two in the coordinate sup norm. -/
theorem rowCoordinates_close (a : Fin 3) (d : Fin 2) (p q : HexCoord) (D : ℝ)
    (hx : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ D)
    (hy : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ D) :
    |(rowTime a d p : ℝ) - (rowTime a d q : ℝ)| ≤ 2 * D ∧
      |(rowLevel a d p : ℝ) - (rowLevel a d q : ℝ)| ≤ 2 * D := by
  obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp hy
  fin_cases a <;> fin_cases d <;> simp [rowTime, rowLevel] <;>
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Positive-area intersection with a row's ball union puts a black anchor within
`2R+4` coordinate units of one of the row's black anchors. -/
theorem tube_anchor_proximity (J : StraightRow) (p : HexCoord) (i : Fin 3) (R : ℝ)
    (harea : 0 < diagonalArea (lozengeRegion
      (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) ∩ rowBallUnion J R)) :
    ∃ n < J.length,
      |(p.1 : ℝ) - ((J.start + n • rowStep J.orientation J.direction).1 : ℝ)| < 2 * R + 4 ∧
      |(p.2 : ℝ) - ((J.start + n • rowStep J.orientation J.direction).2 : ℝ)| < 2 * R + 4 := by
  have hne : (lozengeRegion (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) ∩
      rowBallUnion J R).Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h, diagonalArea] at harea
  obtain ⟨x, hx, hxball⟩ := hne
  obtain ⟨c, ⟨e, he, rfl⟩, hball⟩ := hxball
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
  refine ⟨n, Finset.mem_range.mp hn, ?_⟩
  have hb := lozengeRegion_coordinate_bounds p i x hx
  have hc := lozengeCenter_coordinate_bounds
    (J.start + n • rowStep J.orientation J.direction) J.orientation
  have hbc := triangularBall_coordinate_bounds hball
  change |x.1 - (lozengeCenter (J.tile n)).1| < 2 * R ∧
    |x.2 - (lozengeCenter (J.tile n)).2| < 2 * R at hbc
  change |(lozengeCenter (J.tile n)).1 -
      ((J.start + n • rowStep J.orientation J.direction).1 : ℝ)| ≤ 2 ∧
    |(lozengeCenter (J.tile n)).2 -
      ((J.start + n • rowStep J.orientation J.direction).2 : ℝ)| ≤ 2 at hc
  obtain ⟨hbx0, hbx1⟩ := abs_le.mp hb.1
  obtain ⟨hby0, hby1⟩ := abs_le.mp hb.2
  obtain ⟨hcx0, hcx1⟩ := abs_le.mp hc.1
  obtain ⟨hcy0, hcy1⟩ := abs_le.mp hc.2
  obtain ⟨hx0, hx1⟩ := abs_lt.mp hbc.1
  obtain ⟨hy0, hy1⟩ := abs_lt.mp hbc.2
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

/-- The incoming midpoint of a tile meeting the ball union lies in a window of width
`ceil(10R)`. The bound includes the fixed displacement from tiling closure. -/
theorem tube_midpoint_window (J : StraightRow) (p : HexCoord) (i : Fin 3) {R : ℝ}
    (hR : 2 ≤ R)
    (harea : 0 < diagonalArea (lozengeRegion
      (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) ∩ rowBallUnion J R)) :
    tileIncoming J.orientation J.direction p i ∈ rowWindow J ⌈10 * R⌉₊ := by
  obtain ⟨n, hn, hpx, hpy⟩ := tube_anchor_proximity J p i R harea
  let z := tileIncoming J.orientation J.direction p i
  let w := tileIncoming J.orientation J.direction
    (J.start + n • rowStep J.orientation J.direction) J.orientation
  have hz := tileIncoming_coordinate_bounds J.orientation J.direction p i
  have hw := tileIncoming_coordinate_bounds J.orientation J.direction
    (J.start + n • rowStep J.orientation J.direction) J.orientation
  have hzx : |(z.1 : ℝ) - (p.1 : ℝ)| ≤ 1 := by exact_mod_cast hz.1
  have hzy : |(z.2 : ℝ) - (p.2 : ℝ)| ≤ 1 := by exact_mod_cast hz.2
  have hwx : |(w.1 : ℝ) - ((J.start + n • rowStep J.orientation J.direction).1 : ℝ)| ≤ 1 := by
    exact_mod_cast hw.1
  have hwy : |(w.2 : ℝ) - ((J.start + n • rowStep J.orientation J.direction).2 : ℝ)| ≤ 1 := by
    exact_mod_cast hw.2
  have hzwx : |(z.1 : ℝ) - (w.1 : ℝ)| ≤ 2 * R + 6 := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp hzx
    obtain ⟨h₂, h₃⟩ := abs_le.mp hwx
    obtain ⟨h₄, h₅⟩ := abs_lt.mp hpx
    apply abs_le.mpr
    constructor <;> linarith
  have hzwy : |(z.2 : ℝ) - (w.2 : ℝ)| ≤ 2 * R + 6 := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp hzy
    obtain ⟨h₂, h₃⟩ := abs_le.mp hwy
    obtain ⟨h₄, h₅⟩ := abs_lt.mp hpy
    apply abs_le.mpr
    constructor <;> linarith
  have hcoords := rowCoordinates_close J.orientation J.direction z w (2 * R + 6) hzwx hzwy
  have hceil : 10 * R ≤ (⌈10 * R⌉₊ : ℝ) := Nat.le_ceil _
  have hu : |rowTime J.orientation J.direction z - rowTime J.orientation J.direction w| ≤
      (⌈10 * R⌉₊ : ℤ) := by
    have : |(rowTime J.orientation J.direction z : ℝ) -
        (rowTime J.orientation J.direction w : ℝ)| ≤ (⌈10 * R⌉₊ : ℝ) := by linarith [hcoords.1]
    exact_mod_cast this
  have hq : |rowLevel J.orientation J.direction z - rowLevel J.orientation J.direction w| ≤
      (⌈10 * R⌉₊ : ℤ) := by
    have : |(rowLevel J.orientation J.direction z : ℝ) -
        (rowLevel J.orientation J.direction w : ℝ)| ≤ (⌈10 * R⌉₊ : ℝ) := by linarith [hcoords.2]
    exact_mod_cast this
  have hwEq : w = J.pathStart + n • rowStep J.orientation J.direction := row_tileIncoming J n
  rw [hwEq, (J.midpoint_coordinates n).1] at hu
  rw [hwEq, (J.midpoint_coordinates n).2] at hq
  obtain ⟨hu0, hu1⟩ := abs_le.mp hu
  obtain ⟨hq0, hq1⟩ := abs_le.mp hq
  change z ∈ rowWindow J ⌈10 * R⌉₊
  change (rowTime J.orientation J.direction J.pathStart - (⌈10 * R⌉₊ : ℤ) ≤
      rowTime J.orientation J.direction z ∧
    rowTime J.orientation J.direction z ≤ rowTime J.orientation J.direction J.pathStart +
      J.length + (⌈10 * R⌉₊ : ℤ)) ∧
    (rowLevel J.orientation J.direction J.pathStart - (⌈10 * R⌉₊ : ℤ) ≤
      rowLevel J.orientation J.direction z ∧
    rowLevel J.orientation J.direction z ≤ rowLevel J.orientation J.direction J.pathStart +
      (⌈10 * R⌉₊ : ℤ))
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Canonical black anchor of an ordered honeycomb edge. -/
def tileBlackAnchor (e : HexVertex × HexVertex) : HexCoord :=
  if e.1.2 then e.1.1 else e.2.1

/-- An adjacent edge with specified orientation is its canonical lozenge or its reversal. -/
theorem honeycomb_edge_canonical {e : HexVertex × HexVertex} (he : honeycomb.Adj e.1 e.2) :
    let p := tileBlackAnchor e
    let i := edgeOrientation e.1 e.2
    e = (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) ∨
      e = (whiteVertex (honeycombNeighborCoord p i), blackVertex p) := by
  rcases e with ⟨⟨p, v⟩, ⟨q, w⟩⟩
  change honeycombForward (p, v) (q, w) ∨ honeycombForward (q, w) (p, v) at he
  rcases he with h | h
  · rcases h with ⟨rfl, rfl, i, rfl⟩
    change (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) =
        (blackVertex p, whiteVertex (honeycombNeighborCoord p
          (edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p i))))) ∨ _
    rw [edgeOrientation_blackNeighbor]
    exact Or.inl rfl
  · rcases h with ⟨rfl, rfl, i, rfl⟩
    have ho := edgeOrientation_symm (honeycomb_adj_black_iff q _ |>.mpr ⟨i, rfl⟩)
    simp only [edgeOrientation_blackNeighbor] at ho
    change _ ∨ (whiteVertex (honeycombNeighborCoord q i), blackVertex q) =
      (whiteVertex (honeycombNeighborCoord q
        (edgeOrientation (whiteVertex (honeycombNeighborCoord q i)) (blackVertex q))), blackVertex q)
    rw [← ho]
    exact Or.inr rfl

/-- The exceptional tiles in the source tube, with their original ordered-edge carrier. -/
def exceptionalTubeTiles (φ : Set (HexVertex × HexVertex)) (J : StraightRow) (R : ℝ) :
    Set (HexVertex × HexVertex) :=
  {e ∈ straightTube φ J R |
    edgeOrientation e.1 e.2 = rowExceptionalOrientation J.orientation J.direction}

/-- Exceptional tube tiles inject into the decreasing steps of the enlarged midpoint window. -/
theorem exceptionalTubeTiles_encard (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ φ)
    {R : ℝ} (hR : 2 ≤ R) :
    (exceptionalTubeTiles φ J R).encard ≤ (8 * (⌈10 * R⌉₊ + 1) ^ 2 : ℕ) := by
  let b := rowExceptionalOrientation J.orientation J.direction
  let code := fun e => tileIncoming J.orientation J.direction (tileBlackAnchor e) b
  have hmap : Set.MapsTo code (exceptionalTubeTiles φ J R)
      (rowWindowSteps φ hφ J ⌈10 * R⌉₊) := by
    intro e he
    obtain ⟨⟨heφ, harea⟩, heo⟩ := he
    have hcanon := honeycomb_edge_canonical (hφ.1 e heφ)
    simp only [heo] at hcanon
    have hmatched : Matched φ (blackVertex (tileBlackAnchor e))
        (whiteVertex (honeycombNeighborCoord (tileBlackAnchor e) b)) := by
      rcases hcanon with h | h
      · exact Or.inl (h ▸ heφ)
      · exact Or.inr (h ▸ heφ)
    have harea' : 0 < diagonalArea (lozengeRegion (blackVertex (tileBlackAnchor e),
        whiteVertex (honeycombNeighborCoord (tileBlackAnchor e) b)) ∩ rowBallUnion J R) := by
      rcases hcanon with h | h
      · have hh := congrArg (fun f => diagonalArea (lozengeRegion f ∩ rowBallUnion J R)) h
        rw [hh] at harea
        exact harea
      · have hh := congrArg (fun f => diagonalArea (lozengeRegion f ∩ rowBallUnion J R)) h
        rw [hh] at harea
        simpa only [lozengeRegion, Set.union_comm] using harea
    have hwin := tube_midpoint_window J (tileBlackAnchor e) b hR harea'
    have hstep := midpointPermutation_tile φ hφ J.orientation J.direction
      (tileBlackAnchor e) b hmatched
    have hdec : rowLevel J.orientation J.direction (midpointPermutation φ hφ
        J.orientation J.direction (code e)) = rowLevel J.orientation J.direction (code e) - 1 := by
      rw [show code e = tileIncoming J.orientation J.direction (tileBlackAnchor e) b from rfl,
        hstep]
      exact (midpointStep_coordinates J.orientation J.direction _).2.2
    refine ⟨hwin, ?_, hdec⟩
    apply (midpointPermutation_ne_iff φ hφ J.orientation J.direction _).mp
    intro hfixed
    rw [hfixed] at hdec
    omega
  have hinj : Set.InjOn code (exceptionalTubeTiles φ J R) := by
    intro e he f hf hcode
    have hanchor : tileBlackAnchor e = tileBlackAnchor f := by
      dsimp [code, tileIncoming] at hcode
      split at hcode
      · have h := congrArg (fun p => p + midpointStep J.orientation J.direction b) hcode
        simpa only [sub_add_cancel] using h
      · exact hcode
    have heφ := he.1.1
    have hfφ := hf.1.1
    have heinc : blackVertex (tileBlackAnchor e) = e.1 ∨
        blackVertex (tileBlackAnchor e) = e.2 := by
      rcases honeycomb_edge_canonical (hφ.1 e heφ) with h | h <;> rw [h] <;> simp [tileBlackAnchor, blackVertex, whiteVertex]
    have hfinc : blackVertex (tileBlackAnchor e) = f.1 ∨
        blackVertex (tileBlackAnchor e) = f.2 := by
      rw [hanchor]
      rcases honeycomb_edge_canonical (hφ.1 f hfφ) with h | h <;> rw [h] <;> simp [tileBlackAnchor, blackVertex, whiteVertex]
    obtain ⟨g, hg, hu⟩ := hφ.2 (blackVertex (tileBlackAnchor e))
    exact (hu e ⟨heφ, heinc⟩).trans (hu f ⟨hfφ, hfinc⟩).symm
  exact (Set.encard_le_encard_of_injOn hmap hinj).trans (rowWindowSteps_encard φ hφ J hJ _)

private theorem radius_bound_of_encard_bound {α : Type*} (S : Set α) {R : ℝ}
    (hR : 2 ≤ R) (hS : S.encard ≤ (8 * (⌈10 * R⌉₊ + 1) ^ 2 : ℕ)) :
    (S.encard : ENNReal) ≤ ENNReal.ofReal (1024 * R ^ 2) := by
  have hceil : (⌈10 * R⌉₊ : ℝ) < 10 * R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnonneg : 0 ≤ (⌈10 * R⌉₊ : ℝ) + 1 := by positivity
  have hwidth : (⌈10 * R⌉₊ : ℝ) + 1 ≤ 11 * R := by linarith
  have hreal : (8 * (⌈10 * R⌉₊ + 1) ^ 2 : ℕ) ≤ (1024 * R ^ 2 : ℝ) := by
    push_cast
    have hsq := sq_le_sq₀ hnonneg (by linarith : 0 ≤ 11 * R) |>.mpr hwidth
    nlinarith [sq_nonneg R]
  calc
    (S.encard : ENNReal) ≤ ((8 * (⌈10 * R⌉₊ + 1) ^ 2 : ℕ) : ENNReal) := by
      exact_mod_cast hS
    _ = ENNReal.ofReal ((8 * (⌈10 * R⌉₊ + 1) ^ 2 : ℕ) : ℝ) := by
      simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1024 * R ^ 2) := ENNReal.ofReal_le_ofReal hreal

/-- `lem:straight-tube#band-count`, the proof of Lemma 3.3 [`lem:straight-tube`]. Both bands, the enlarged window including
the end pieces, and the actual tiling closure have a uniform quadratic bound. The width
`ceil(10R)` incorporates the fixed enlargement from tile diameters. The one
absolute bound is quantified before the radius, row and tiling. -/
theorem straightTube_bandCount :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ J : StraightRow,
      ∀ φ : Set (HexVertex × HexVertex), ∀ hφ : IsPerfectHoneycombMatching φ,
      (J.tiles : Set _) ⊆ φ →
      (((rowBandSteps φ hφ J ⌈10 * R⌉₊ true).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) ∧
      (((rowBandSteps φ hφ J ⌈10 * R⌉₊ false).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) ∧
      (((rowWindowSteps φ hφ J ⌈10 * R⌉₊).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) ∧
      (((exceptionalTubeTiles φ J R).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) := by
  refine ⟨1024, by norm_num, ?_⟩
  intro R hR J φ hφ hJ
  have hwidth : ((⌈10 * R⌉₊ : ℕ∞) ^ 2) ≤ (8 * (⌈10 * R⌉₊ + 1) ^ 2 : ℕ) := by
    have hsq : (⌈10 * R⌉₊ : ℕ) ^ 2 ≤ (⌈10 * R⌉₊ + 1) ^ 2 := by gcongr; omega
    have hnat : (⌈10 * R⌉₊ : ℕ) ^ 2 ≤ 8 * (⌈10 * R⌉₊ + 1) ^ 2 := by omega
    exact_mod_cast hnat
  exact ⟨radius_bound_of_encard_bound _ hR ((rowBandSteps_upper_encard φ hφ J hJ _).trans hwidth),
    radius_bound_of_encard_bound _ hR ((rowBandSteps_lower_encard φ hφ J hJ _).trans hwidth),
    radius_bound_of_encard_bound _ hR (rowWindowSteps_encard φ hφ J hJ _),
    radius_bound_of_encard_bound _ hR (exceptionalTubeTiles_encard φ hφ J hJ hR)⟩

/-- Lemma 3.3 [`lem:straight-tube`], with the absolute constant scoped first.
The exceptional orientation depends only on the row's orientation and direction. Cardinalities
are extended-valued, so the conclusion also proves that the exceptional set is finite. -/
theorem straightTube_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ J : StraightRow,
      ∀ φ : Set (HexVertex × HexVertex), IsPerfectHoneycombMatching φ →
      (J.tiles : Set _) ⊆ φ →
      ∃ b : Fin 3, b = rowExceptionalOrientation J.orientation J.direction ∧
        (({e ∈ straightTube φ J R | edgeOrientation e.1 e.2 = b}.encard : ENNReal) ≤
          ENNReal.ofReal (C * R ^ 2)) ∧
        (∃ centers : Set DiagonalPoint, rowBallUnion J R = triangularBallUnion centers R) ∧
        (Finset.univ.image (fun p : Fin 3 × Fin 2 =>
          (p.1, rowExceptionalOrientation p.1 p.2))).card ≤ 6 := by
  obtain ⟨C, hC, hbound⟩ := straightTube_bandCount
  refine ⟨C, hC, ?_⟩
  intro R hR J φ hφ hJ
  exact ⟨rowExceptionalOrientation J.orientation J.direction, rfl,
    (hbound R hR J φ hφ hJ).2.2.2,
    ⟨lozengeCenter '' (J.tiles : Set (HexVertex × HexVertex)), rfl⟩,
    row_orientation_pairs_card⟩

/-!
## Statements

### `lem:straight-tube#band-count`, the proof of Lemma 3.3 [`lem:straight-tube`]

```lean
theorem straightTube_bandCount :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ J : StraightRow,
      ∀ φ : Set (HexVertex × HexVertex), ∀ hφ : IsPerfectHoneycombMatching φ,
      (J.tiles : Set _) ⊆ φ →
      (((rowBandSteps φ hφ J ⌈10 * R⌉₊ true).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) ∧
      (((rowBandSteps φ hφ J ⌈10 * R⌉₊ false).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) ∧
      (((rowWindowSteps φ hφ J ⌈10 * R⌉₊).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2)) ∧
      (((exceptionalTubeTiles φ J R).encard : ENNReal) ≤
        ENNReal.ofReal (C * R ^ 2))
```

- Absolute constant: `∃ C : ℝ, 0 < C` comes before every radius, row and tiling.
- Every `R ≥ 2`: `∀ R : ℝ, 2 ≤ R →`.
- Row in a full-plane tiling: `J`, `φ`, `hφ`, and `(J.tiles : Set _) ⊆ φ`.
- Fixed affine path coordinates: `rowTime`, `rowLevel`, and the construction in
  `straightTube_pathStructure`; `midpointStep_uv` proves the stated step vectors.
- Row on level zero for its length: `rowBandSteps` subtracts the initial row time and level;
  `StraightRow.midpoint_coordinates` proves those coordinates along the row.
- Upper band bound: first conjunct, with width `ceil(10R)` including a fixed tile enlargement.
- Lower band bound: second conjunct, using the left boundary and reversed time.
- At most width many paths and width many decreasing steps per path: the injection in
  `decreasingSteps_encard_le_of_crossing_bounds` records boundary-crossing and initial levels.
- End pieces contribute `O(R²)`: third conjunct bounds the entire window, including both end
  rectangles; `midpointRectangle_encard` counts their integer midpoint coordinates.
- Tiling closure and total `CR²`: fourth conjunct counts actual exceptional tube tiles;
  `tube_midpoint_window` includes every positive-area-intersecting tile in the enlarged window.
- Cardinalities are extended-valued: coercion from `Set.encard` to `ENNReal` preserves infinite
  counts; finite right-hand sides prove finiteness as well as the numerical estimates.
- One constant works for all four bounds: the proof uses `C = 1024`.

### Lemma 3.3 [`lem:straight-tube`]

```lean
theorem straightTube_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ J : StraightRow,
      ∀ φ : Set (HexVertex × HexVertex), IsPerfectHoneycombMatching φ →
      (J.tiles : Set _) ⊆ φ →
      ∃ b : Fin 3, b = rowExceptionalOrientation J.orientation J.direction ∧
        (({e ∈ straightTube φ J R | edgeOrientation e.1 e.2 = b}.encard : ENNReal) ≤
          ENNReal.ofReal (C * R ^ 2)) ∧
        (∃ centers : Set DiagonalPoint, rowBallUnion J R = triangularBallUnion centers R) ∧
        (Finset.univ.image (fun p : Fin 3 × Fin 2 =>
          (p.1, rowExceptionalOrientation p.1 p.2))).card ≤ 6
```

- Absolute constant: `∃ C : ℝ, 0 < C` is first, before the radius, row and tiling.
- Every radius `R ≥ 2`: `∀ R : ℝ, 2 ≤ R →`.
- Row of `ℓ` identical lozenges along an edge direction: `J : StraightRow`, as defined using
  the existing honeycomb edges and the six `rowStep` choices; `J.length` is the tile count.
- Full-plane tiling containing the row: `φ`, `IsPerfectHoneycombMatching φ`, and row inclusion.
- Orientation determined solely by row orientation and direction: `∃ b` and
  `b = rowExceptionalOrientation J.orientation J.direction`.
- At most `CR²` exceptional lozenges in the tiling closure: the cardinal bound in the second
  conjunct; `straightTube` is defined by positive-area intersection with the ball union.
- Neighborhood before closure is a union of radius-`R` balls: `∃ centers` and the displayed
  equality with `triangularBallUnion centers R`.
- At most six ordered orientation pairs: the final `Finset.univ.image` cardinal bound.
- No finiteness assumption added: extended-valued counts include every tiling; the bound proves
  the exceptional set finite. The proof reuses `straightTube_bandCount`.
-/

end TiltedIsing.Impl.Lozenge

end
