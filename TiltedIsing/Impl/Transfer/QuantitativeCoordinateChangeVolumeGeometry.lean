-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeMeasure

import TiltedIsing.Impl.Transfer.LiftGeometry
import TiltedIsing.Impl.Lozenge.TorusLift
import Mathlib.Tactic

/-!
# The stepped occupied region in the coordinate-change chart

The physical piecewise-constant filling and the diagonal stepped boundary used in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. Physical points are assigned to the
half-open unit cell immediately above their coordinate; this is the cell convention behind
`φᵖᶜ(u)=φ(⌊u⌋)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The upper-corner cube index of a physical point in the half-open unit-cell convention
(§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeCellIndex (x : ℝ × ℝ × ℝ) : Cube :=
  (⌊x.1⌋ + 1, ⌊x.2.1⌋ + 1, ⌊x.2.2⌋ + 1)

/-- The actual piecewise physical occupied region of a plane matching. It is the union of its
occupied half-open unit cells; each cell with upper corner `c` is `[c₁-1,c₁) × [c₂-1,c₂) ×
[c₃-1,c₃)`. -/
def matchingPhysicalOccupiedRegion (M : PlaneHoneycombMatching) : Set (ℝ × ℝ × ℝ) :=
  {x | matchingSurface M (coordinateChangeCellIndex x) = true}

/-- The real occupied region is a coordinatewise down-set, inherited from monotonicity of the
cube configuration (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem matchingPhysicalOccupiedRegion_downset (M : PlaneHoneycombMatching) :
    ∀ ⦃x y : ℝ × ℝ × ℝ⦄, y ∈ matchingPhysicalOccupiedRegion M →
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 →
      x ∈ matchingPhysicalOccupiedRegion M := by
  intro x y hy hxy₀ hxy₁ hxy₂
  have hfloor₀ : ⌊x.1⌋ ≤ ⌊y.1⌋ := Int.floor_mono hxy₀
  have hfloor₁ : ⌊x.2.1⌋ ≤ ⌊y.2.1⌋ := Int.floor_mono hxy₁
  have hfloor₂ : ⌊x.2.2⌋ ≤ ⌊y.2.2⌋ := Int.floor_mono hxy₂
  have hindex : coordinateChangeCellIndex x ≤ coordinateChangeCellIndex y := by
    exact ⟨by dsimp [coordinateChangeCellIndex]; omega,
      ⟨by dsimp [coordinateChangeCellIndex]; omega,
        by dsimp [coordinateChangeCellIndex]; omega⟩⟩
  exact (matchingSurface_monotone M).downward _ _ hindex hy

/-- The coordinatewise relation on physical three-space points. -/
def CoordinatewiseLE (x y : ℝ × ℝ × ℝ) : Prop :=
  x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2

/-- A chart line is ordered coordinatewise by its vertical parameter. -/
theorem coordinateChangePhysicalChart_mono (α : DiagonalPoint) (t : DiagonalPoint)
    {r s : ℝ} (hrs : r ≤ s) :
    CoordinatewiseLE (coordinateChangePhysicalChart α t r)
      (coordinateChangePhysicalChart α t s) := by
  rcases t with ⟨t₁, t₂⟩
  dsimp [CoordinatewiseLE, coordinateChangePhysicalChart]
  constructor
  · linarith
  · constructor <;> linarith

/-- Changing the chart parameter translates all three physical coordinates by the same amount.
This is the diagonal line direction in §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangePhysicalChart_sub_shift (α t : DiagonalPoint) (r δ : ℝ) :
    coordinateChangePhysicalChart α t (r - δ) =
      ((coordinateChangePhysicalChart α t r).1 - δ,
        (coordinateChangePhysicalChart α t r).2.1 - δ,
        (coordinateChangePhysicalChart α t r).2.2 - δ) := by
  rcases t with ⟨t₁, t₂⟩
  ext <;> simp [coordinateChangePhysicalChart] <;> ring

/-- Positive version of `coordinateChangePhysicalChart_sub_shift`. -/
theorem coordinateChangePhysicalChart_add_shift (α t : DiagonalPoint) (r δ : ℝ) :
    coordinateChangePhysicalChart α t (r + δ) =
      ((coordinateChangePhysicalChart α t r).1 + δ,
        (coordinateChangePhysicalChart α t r).2.1 + δ,
        (coordinateChangePhysicalChart α t r).2.2 + δ) := by
  rcases t with ⟨t₁, t₂⟩
  ext <;> simp [coordinateChangePhysicalChart] <;> ring

/-- Cell membership below a stepped surface point: shifting the surface coordinate by a small
negative diagonal amount places the point in a cell whose index is no larger than the occupied
cube `c`. -/
private theorem cellIndex_sub_shift_le (c : Cube) (i : Fin 3)
    (x : Fin 3 → ℝ) (hface : OnCubeFace c i x) (δ : ℝ)
    (hδ₀ : 0 < δ) :
    coordinateChangeCellIndex
      (x 0 - 1 / 2 - δ, x 1 - 1 / 2 - δ, x 2 - 1 / 2 - δ) ≤ c := by
  have hb := hface.bounds
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · dsimp [coordinateChangeCellIndex]
    have hi : x 0 - 1 / 2 - δ < (cubeCoord c 0 : ℝ) := by
      have hx := (hb 0).2
      linarith
    have hf : ⌊x 0 - 1 / 2 - δ⌋ < cubeCoord c 0 := by
      rw [Int.floor_lt]
      exact_mod_cast hi
    have hf' : ⌊x 0 - 1 / 2 - δ⌋ < c.1 := by simpa [cubeCoord] using hf
    omega
  · dsimp [coordinateChangeCellIndex]
    have hi : x 1 - 1 / 2 - δ < (cubeCoord c 1 : ℝ) := by
      have hx := (hb 1).2
      linarith
    have hf : ⌊x 1 - 1 / 2 - δ⌋ < cubeCoord c 1 := by
      rw [Int.floor_lt]
      exact_mod_cast hi
    have hf' : ⌊x 1 - 1 / 2 - δ⌋ < c.2.1 := by simpa [cubeCoord] using hf
    omega
  · dsimp [coordinateChangeCellIndex]
    have hi : x 2 - 1 / 2 - δ < (cubeCoord c 2 : ℝ) := by
      have hx := (hb 2).2
      linarith
    have hf : ⌊x 2 - 1 / 2 - δ⌋ < cubeCoord c 2 := by
      rw [Int.floor_lt]
      exact_mod_cast hi
    have hf' : ⌊x 2 - 1 / 2 - δ⌋ < c.2.2 := by simpa [cubeCoord] using hf
    omega

/-- Cell membership above a stepped surface point: the chart-line point lies in a cell whose
index is at least the adjacent vacant cube `c+eᵢ`. -/
private theorem cellIndex_add_shift_ge (c : Cube) (i : Fin 3)
    (x : Fin 3 → ℝ) (hface : OnCubeFace c i x) (δ : ℝ)
    (hδ₀ : 0 < δ) :
    c + unitVec i ≤ coordinateChangeCellIndex
      (x 0 - 1 / 2 + δ, x 1 - 1 / 2 + δ, x 2 - 1 / 2 + δ) := by
  have hb := hface.bounds
  have hlow0 : (c.1 : ℝ) - 1 / 2 ≤ x 0 := by simpa [cubeCoord] using (hb 0).1
  have hlow1 : (c.2.1 : ℝ) - 1 / 2 ≤ x 1 := by simpa [cubeCoord] using (hb 1).1
  have hlow2 : (c.2.2 : ℝ) - 1 / 2 ≤ x 2 := by simpa [cubeCoord] using (hb 2).1
  have hlo0 : c.1 ≤ ⌊x 0 - 1 / 2 + δ⌋ + 1 := by
    have hi : (c.1 : ℝ) - 1 < x 0 - 1 / 2 + δ := by linarith [hlow0, hδ₀]
    have hf : c.1 - 1 ≤ ⌊x 0 - 1 / 2 + δ⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hi.le
    omega
  have hlo1 : c.2.1 ≤ ⌊x 1 - 1 / 2 + δ⌋ + 1 := by
    have hi : (c.2.1 : ℝ) - 1 < x 1 - 1 / 2 + δ := by linarith [hlow1, hδ₀]
    have hf : c.2.1 - 1 ≤ ⌊x 1 - 1 / 2 + δ⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hi.le
    omega
  have hlo2 : c.2.2 ≤ ⌊x 2 - 1 / 2 + δ⌋ + 1 := by
    have hi : (c.2.2 : ℝ) - 1 < x 2 - 1 / 2 + δ := by linarith [hlow2, hδ₀]
    have hf : c.2.2 - 1 ≤ ⌊x 2 - 1 / 2 + δ⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hi.le
    omega
  fin_cases i
  · have hxi : x 0 = (c.1 : ℝ) + 1 / 2 := by simpa [cubeCoord] using hface.1
    have hi : (c.1 : ℝ) < x 0 - 1 / 2 + δ := by rw [hxi]; linarith
    have hf : c.1 ≤ ⌊x 0 - 1 / 2 + δ⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hi.le
    have hn : c.1 + 1 ≤ ⌊x 0 - 1 / 2 + δ⌋ + 1 := by omega
    change c + (1, 0, 0) ≤
      (⌊x 0 - 1 / 2 + δ⌋ + 1, ⌊x 1 - 1 / 2 + δ⌋ + 1,
        ⌊x 2 - 1 / 2 + δ⌋ + 1)
    change c.1 + 1 ≤ ⌊x 0 - 1 / 2 + δ⌋ + 1 ∧
      c.2.1 + 0 ≤ ⌊x 1 - 1 / 2 + δ⌋ + 1 ∧
      c.2.2 + 0 ≤ ⌊x 2 - 1 / 2 + δ⌋ + 1
    omega
  · have hxi : x 1 = (c.2.1 : ℝ) + 1 / 2 := by simpa [cubeCoord] using hface.1
    have hi : (c.2.1 : ℝ) < x 1 - 1 / 2 + δ := by rw [hxi]; linarith
    have hf : c.2.1 ≤ ⌊x 1 - 1 / 2 + δ⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hi.le
    have hn : c.2.1 + 1 ≤ ⌊x 1 - 1 / 2 + δ⌋ + 1 := by omega
    change c + (0, 1, 0) ≤
      (⌊x 0 - 1 / 2 + δ⌋ + 1, ⌊x 1 - 1 / 2 + δ⌋ + 1,
        ⌊x 2 - 1 / 2 + δ⌋ + 1)
    change c.1 + 0 ≤ ⌊x 0 - 1 / 2 + δ⌋ + 1 ∧
      c.2.1 + 1 ≤ ⌊x 1 - 1 / 2 + δ⌋ + 1 ∧
      c.2.2 + 0 ≤ ⌊x 2 - 1 / 2 + δ⌋ + 1
    omega
  · have hxi : x 2 = (c.2.2 : ℝ) + 1 / 2 := by simpa [cubeCoord] using hface.1
    have hi : (c.2.2 : ℝ) < x 2 - 1 / 2 + δ := by rw [hxi]; linarith
    have hf : c.2.2 ≤ ⌊x 2 - 1 / 2 + δ⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hi.le
    have hn : c.2.2 + 1 ≤ ⌊x 2 - 1 / 2 + δ⌋ + 1 := by omega
    change c + (0, 0, 1) ≤
      (⌊x 0 - 1 / 2 + δ⌋ + 1, ⌊x 1 - 1 / 2 + δ⌋ + 1,
        ⌊x 2 - 1 / 2 + δ⌋ + 1)
    change c.1 + 0 ≤ ⌊x 0 - 1 / 2 + δ⌋ + 1 ∧
      c.2.1 + 0 ≤ ⌊x 1 - 1 / 2 + δ⌋ + 1 ∧
      c.2.2 + 1 ≤ ⌊x 2 - 1 / 2 + δ⌋ + 1
    omega

/-- A boundary plaquette separates occupied cells below from vacant cells above along every
diagonal line through an interior point of the plaquette. This is the down-set argument used in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem matchingPhysicalOccupiedRegion_surface_crossing
    (M : PlaneHoneycombMatching) (c : Cube) (i : Fin 3)
    (hfacePlaquette : IsSurfacePlaquette (matchingSurface M) c i)
    (x : Fin 3 → ℝ) (hface : OnCubeFace c i x) (δ : ℝ)
    (hδ₀ : 0 < δ) :
    (x 0 - 1 / 2 - δ, x 1 - 1 / 2 - δ, x 2 - 1 / 2 - δ) ∈
        matchingPhysicalOccupiedRegion M ∧
      (x 0 - 1 / 2 + δ, x 1 - 1 / 2 + δ, x 2 - 1 / 2 + δ) ∉
        matchingPhysicalOccupiedRegion M := by
  have hc : matchingSurface M c = true := hfacePlaquette.1
  have hv : matchingSurface M (c + unitVec i) = false := hfacePlaquette.2
  have hbelow := cellIndex_sub_shift_le c i x hface δ hδ₀
  have habove := cellIndex_add_shift_ge c i x hface δ hδ₀
  constructor
  · exact (matchingSurface_monotone M).downward _ _ hbelow hc
  · intro hmem
    have hbad := (matchingSurface_monotone M).downward _ _ habove hmem
    rw [hv] at hbad
    cases hbad

/-- The canonical real diagonal lift gives the whole stepped boundary. This is the range identity
from `positive_density_proper_lift_lift_geometry`, written with its canonical height function. -/
theorem centeredMatchingSurface_eq_range_diagonalLiftHeight
    (M : PlaneHoneycombMatching) :
    centeredMatchingSurface M = Set.range (diagonalGraphLift (diagonalLiftHeight M)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    let t := diagonalCoordinates x
    have hp := diagonalSurfacePoint_spec M t
    have hxy := steppedSurface_projection_injective (matchingSurface_monotone M)
      hp.1 hx (hp.2.trans rfl)
    refine ⟨t, ?_⟩
    rw [← hxy]
    exact (diagonalLiftPoint_eq_graph M t).symm
  · rintro ⟨t, rfl⟩
    refine ⟨diagonalSurfacePoint M t, (diagonalSurfacePoint_spec M t).1, ?_⟩
    exact diagonalLiftPoint_eq_graph M t

/-- Convert the graph lift's `Fin 3` vector to the nested product coordinates used by the
physical chart. -/
def coordinateChangeGraphTuple (f : DiagonalPoint → ℝ) (t : DiagonalPoint) :
    ℝ × ℝ × ℝ := (t.1 + f t, t.2 + f t, f t)

/-- The centered physical occupied region crosses each chart line at the canonical lifted height.
For every positive displacement, the lower point is occupied and the upper point is vacant. -/
theorem matchingPhysicalOccupiedRegion_chart_crossing
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (t : DiagonalPoint)
    (δ : ℝ) (hδ₀ : 0 < δ) :
    coordinateChangePhysicalChart α t
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 - δ) ∈
        matchingPhysicalOccupiedRegion M ∧
      coordinateChangePhysicalChart α t
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 + δ) ∉
        matchingPhysicalOccupiedRegion M := by
  have hgraph := centeredMatchingSurface_eq_range_diagonalLiftHeight M
  have hmem : diagonalGraphLift (diagonalLiftHeight M) t ∈ centeredMatchingSurface M := by
    rw [hgraph]
    exact ⟨t, rfl⟩
  rcases hmem with ⟨x, hx, hxeq⟩
  rcases hx with ⟨c, i, hplaquette, hface⟩
  have htuple :
      coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2) =
        (x 0 - 1 / 2, x 1 - 1 / 2, x 2 - 1 / 2) := by
    have hx0 : x 0 - 1 / 2 = t.1 + diagonalLiftHeight M t := by
      have h := congrFun hxeq 0
      simpa [diagonalGraphLift] using h
    have hx1 : x 1 - 1 / 2 = t.2 + diagonalLiftHeight M t := by
      have h := congrFun hxeq 1
      simpa [diagonalGraphLift] using h
    have hx2 : x 2 - 1 / 2 = diagonalLiftHeight M t := by
      have h := congrFun hxeq 2
      simpa [diagonalGraphLift] using h
    have hgraphTuple :
        (t.1 + diagonalLiftHeight M t, t.2 + diagonalLiftHeight M t,
          diagonalLiftHeight M t) = (x 0 - 1 / 2, x 1 - 1 / 2, x 2 - 1 / 2) := by
      exact Prod.ext hx0.symm (Prod.ext hx1.symm hx2.symm)
    rw [coordinateChangePhysicalChart_surfacePoint]
    exact hgraphTuple
  have hminus :
      coordinateChangePhysicalChart α t
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 - δ) =
        (x 0 - 1 / 2 - δ, x 1 - 1 / 2 - δ, x 2 - 1 / 2 - δ) := by
    calc
      _ = ((coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).1 - δ,
        (coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).2.1 - δ,
        (coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).2.2 - δ) :=
            coordinateChangePhysicalChart_sub_shift α t _ δ
      _ = (x 0 - 1 / 2 - δ, x 1 - 1 / 2 - δ, x 2 - 1 / 2 - δ) := by
        rw [htuple]
  have hplus :
      coordinateChangePhysicalChart α t
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 + δ) =
        (x 0 - 1 / 2 + δ, x 1 - 1 / 2 + δ, x 2 - 1 / 2 + δ) := by
    calc
      _ = ((coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).1 + δ,
        (coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).2.1 + δ,
        (coordinateChangePhysicalChart α t
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).2.2 + δ) :=
            coordinateChangePhysicalChart_add_shift α t _ δ
      _ = (x 0 - 1 / 2 + δ, x 1 - 1 / 2 + δ, x 2 - 1 / 2 + δ) := by
        rw [htuple]
  rw [hminus, hplus]
  exact matchingPhysicalOccupiedRegion_surface_crossing M c i hplaquette x hface δ hδ₀

/-- The occupied region is exactly the lower ray on each diagonal chart line, apart from its
boundary point. The endpoint is the centered diagonal height `f(t)+α·t`. -/
theorem matchingPhysicalOccupiedRegion_chart_section
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (t : DiagonalPoint) :
    (∀ r : ℝ,
      r < diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 →
        coordinateChangePhysicalChart α t r ∈ matchingPhysicalOccupiedRegion M) ∧
    (∀ r : ℝ,
      diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 < r →
        coordinateChangePhysicalChart α t r ∉ matchingPhysicalOccupiedRegion M) := by
  constructor
  · intro r hr
    let g := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
    let δ := (g - r) / 2
    have hδ : 0 < δ := by dsimp [δ, g]; linarith
    have hparam : r ≤ g - δ := by dsimp [δ, g]; linarith
    have hcross := matchingPhysicalOccupiedRegion_chart_crossing M α t δ hδ
    have hmono := coordinateChangePhysicalChart_mono α t hparam
    exact matchingPhysicalOccupiedRegion_downset M hcross.1 hmono.1 hmono.2.1 hmono.2.2
  · intro r hr hmem
    let g := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
    let δ := (r - g) / 2
    have hδ : 0 < δ := by dsimp [δ, g]; linarith
    have hparam : g + δ ≤ r := by dsimp [δ, g]; linarith
    have hcross := matchingPhysicalOccupiedRegion_chart_crossing M α t δ hδ
    have hmono := coordinateChangePhysicalChart_mono α t hparam
    have hforced := matchingPhysicalOccupiedRegion_downset M hmem
      hmono.1 hmono.2.1 hmono.2.2
    exact hcross.2 hforced

/-- Integer-height threshold conversion for the half-open unit-cell convention. -/
private theorem real_lt_intHeight_sub_one_iff (z : ℝ) (h : ℤ) :
    z < (h : ℝ) - 1 ↔ ⌊z⌋ + 1 < h := by
  constructor
  · intro hz
    have hz' : (⌊z⌋ : ℝ) + 1 < (h : ℝ) := by
      have hfloor := Int.floor_le z
      linarith
    exact_mod_cast hz'
  · intro hz
    have hz' : ((⌊z⌋ + 1 : ℤ) : ℝ) < (h : ℝ) := by exact_mod_cast hz
    have hzInt : ⌊z⌋ + 2 ≤ h := by omega
    have hzCast : (⌊z⌋ : ℝ) + 2 ≤ (h : ℝ) := by exact_mod_cast hzInt
    have hfloor := Int.lt_floor_add_one z
    linarith

/-- The occupied-cell definition is the source's physical piecewise-constant height region.
Here the graph condition for the matching surface is supplied by the proper-lift conclusion.
The Palm shift in `physicalPalmReferenceHeight` converts the cell upper corner `⌊u⌋+1` to the
source's `φ(⌊u⌋)` convention (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem matchingPhysicalOccupiedRegion_iff_piecewiseHeight
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (u : DiagonalPoint) (z : ℝ) :
    (u.1, u.2, z) ∈ matchingPhysicalOccupiedRegion M ↔
      z < (physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) := by
  change matchingSurface M (coordinateChangeCellIndex (u.1, u.2, z)) = true ↔ _
  have hcell := hgraph (⌊u.1⌋ + 1, ⌊u.2⌋ + 1) (⌊z⌋ + 1)
  have hcell' : matchingSurface M (⌊u.1⌋ + 1, ⌊u.2⌋ + 1, ⌊z⌋ + 1) =
      decide (⌊z⌋ + 1 < columnHeight (matchingSurface M)
        (⌊u.1⌋ + 1, ⌊u.2⌋ + 1)) := by simpa using hcell
  change matchingSurface M (⌊u.1⌋ + 1, ⌊u.2⌋ + 1, ⌊z⌋ + 1) = true ↔ _
  rw [hcell']
  simp only [decide_eq_true_eq]
  simpa [physicalPalmReferenceHeight, coordinateChangeCellIndex] using
    (real_lt_intHeight_sub_one_iff z
      (TiltedIsing.columnHeight (matchingSurface M) (⌊u.1⌋ + 1, ⌊u.2⌋ + 1))).symm

/-- In the source physical chart, the cellwise occupied-set condition is precisely the physical
piecewise-height inequality except on the graph itself. This is the line-section statement used
before applying Fubini in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangePhysicalChart_occupied_iff_piecewiseHeight
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (t : DiagonalPoint) (r : ℝ)
    (hr : r ≠ diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2) :
    (coordinateChangePhysicalChart α t r).2.2 <
        (physicalPalmReferenceHeight M
          (⌊(coordinateChangePhysicalChart α t r).1⌋,
            ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ) ↔
      r < diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 := by
  have hpiece := matchingPhysicalOccupiedRegion_iff_piecewiseHeight M hgraph
    ((coordinateChangePhysicalChart α t r).1,
      (coordinateChangePhysicalChart α t r).2.1)
    (coordinateChangePhysicalChart α t r).2.2
  let g := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  have hsection := matchingPhysicalOccupiedRegion_chart_section M α t
  have hneq : r ≠ g := by simpa [g] using hr
  have hsection' :
      coordinateChangePhysicalChart α t r ∈ matchingPhysicalOccupiedRegion M ↔ r < g := by
    by_cases hlt : r < g
    · constructor
      · intro _
        exact hlt
      · intro _
        exact hsection.1 r hlt
    · have hle : g ≤ r := le_of_not_gt hlt
      have hne : g ≠ r := Ne.symm hneq
      have hgt : g < r := lt_of_le_of_ne hle hne
      constructor
      · intro hmem
        exact (hsection.2 r hgt hmem).elim
      · intro hparam
        exact False.elim ((not_lt_of_ge hle) hparam)
  exact hpiece.symm.trans hsection'

/-- The limiting reference half-space is `r<0` in the physical chart, since its signed height
is `r/ρ₃`. This is the reference-plane computation in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangePhysicalChart_referenceHalfspace
    (α t : DiagonalPoint) (r : ℝ) (hρ : 0 < 1 - α.1 - α.2) :
    (coordinateChangePhysicalChart α t r).2.2 +
        (α.1 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).1 +
        (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).2.1 < 0 ↔ r < 0 := by
  rw [coordinateChangePhysicalChart_referenceHeight α t r hρ]
  rw [div_lt_iff₀ hρ]
  simp

/-! ### Statement — geometric bridge for the proof of Proposition 6.6 [`prop:physical-height-transfer`]

`matchingPhysicalOccupiedRegion_chart_crossing`, verbatim:

```lean
theorem matchingPhysicalOccupiedRegion_chart_crossing
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (t : DiagonalPoint)
    (δ : ℝ) (hδ₀ : 0 < δ) :
    coordinateChangePhysicalChart α t
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 - δ) ∈
        matchingPhysicalOccupiedRegion M ∧
      coordinateChangePhysicalChart α t
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 + δ) ∉
        matchingPhysicalOccupiedRegion M
```

- Source physical region `z < φᵖᶜ(u)`: `matchingPhysicalOccupiedRegion M` is the union of the occupied half-open unit cells, with the cell index convention induced by `φ(⌊u⌋)`.
- Source diagonal surface point `(t₁+f(t),t₂+f(t),f(t))`: the canonical `diagonalLiftHeight M` and `centeredMatchingSurface_eq_range_diagonalLiftHeight`.
- Source chart line with `r=g(t)`: `coordinateChangePhysicalChart` and the displayed central parameter `f(t)+α·t`.
- Source down-set argument at §6.1 [`sec:quantitative-coordinate-change`]: `matchingPhysicalOccupiedRegion_downset` and `matchingPhysicalOccupiedRegion_surface_crossing`.
- The two strict sides hold for each `δ>0`; the value on the cell boundary itself is intentionally immaterial. The paper does not discuss cell boundaries: the proof of Proposition 6.6 [`prop:physical-height-transfer`] writes the occupied set and its limiting half-space as `r < g(t)` and `r < 0` and integrates the difference of their indicators.
- The full lower-ray/upper-ray statement is `matchingPhysicalOccupiedRegion_chart_section`; the endpoint value is excluded, matching the cell-boundary convention.
- `matchingPhysicalOccupiedRegion_iff_piecewiseHeight` identifies the occupied-cell set with `z<φ(⌊u⌋)` when the proper-lift graph condition holds.
- `coordinateChangePhysicalChart_occupied_iff_piecewiseHeight` identifies the two regions along every chart line away from the graph. The exceptional value is a singleton on each line; the global Fubini step also needs integrability.
- `coordinateChangePhysicalChart_referenceHalfspace` converts the reference half-space to `r<0` using the source's `ρ₃>0` relation.
- This is the geometric ray-section bridge; the integrated signed-volume identity still requires the Fubini/change-of-variables assembly in the proof of Proposition 6.6 [`prop:physical-height-transfer`].
-/

end TiltedIsing.Impl.Transfer

end
