-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFull
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

public section

namespace TiltedIsing.V2

open MeasureTheory Set Filter
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

private theorem centeredHeight_barycentric
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (x : HexCoord) (b : Bool) (u v : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (horder : if b then v ≤ u else u ≤ v) :
    let t := ((x.1 : ℝ) + u, (x.2 : ℝ) + v)
    let y := (x.1 + (if b then 1 else 0), x.2 + (if b then 0 else 1))
    let z := (x.1 + 1, x.2 + 1)
    let g := fun q => quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord q)
    quantitativeCoordinateChangeG ν M t =
      (1 - max u v) * g x + (max u v - min u v) * g y + min u v * g z := by
  dsimp only
  obtain ⟨q, hq⟩ := packet8_liftHeight_on_triangle M (x, b)
  have ht : ((x.1 : ℝ) + u, (x.2 : ℝ) + v) ∈ triangleRegion (x, b) := by
    apply (mem_triangleRegion_iff _ _).2
    cases b <;> simp at horder ⊢ <;> exact ⟨hu, hu', hv, hv', by linarith⟩
  have hx : diagonalPointOfHexCoord x ∈ triangleRegion (x, b) := by
    apply (mem_triangleRegion_iff _ _).2
    cases b <;> simp [diagonalPointOfHexCoord]
  have hy : diagonalPointOfHexCoord
      (x.1 + (if b then 1 else 0), x.2 + (if b then 0 else 1)) ∈ triangleRegion (x, b) := by
    apply (mem_triangleRegion_iff _ _).2
    cases b <;> simp [diagonalPointOfHexCoord, Int.cast_add]
  have hz : diagonalPointOfHexCoord (x.1 + 1, x.2 + 1) ∈ triangleRegion (x, b) := by
    apply (mem_triangleRegion_iff _ _).2
    cases b <;> simp [diagonalPointOfHexCoord, Int.cast_add]
  simp only [quantitativeCoordinateChangeG, hq _ ht, hq _ hx, hq _ hy, hq _ hz]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at horder ⊢
    simp only [max_eq_right horder, min_eq_left horder, diagonalPointOfHexCoord,
      add_zero, Int.cast_add, Int.cast_one, diagonalFaceHeight]
    split_ifs <;> ring
  · simp only [↓reduceIte] at horder ⊢
    simp only [max_eq_left horder, min_eq_right horder, diagonalPointOfHexCoord,
      add_zero, Int.cast_add, Int.cast_one, diagonalFaceHeight]
    split_ifs <;> ring

private theorem floor_shift_before {x r : ℝ}
    (hr : 0 ≤ r) (hx : r < 1 - (x - ⌊x⌋)) :
    ⌊x + r⌋ = ⌊x⌋ := by
  rw [Int.floor_eq_iff]
  constructor <;> have := Int.floor_le x <;> linarith

private theorem floor_shift_after {x r : ℝ}
    (hr : r < 1) (hx : 1 - (x - ⌊x⌋) ≤ r) :
    ⌊x + r⌋ = ⌊x⌋ + 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> have := Int.lt_floor_add_one x <;> linarith

private theorem intervalIntegrable_eq_const_on_Ico {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (h : ∀ r ∈ Ico a b, f r = c) :
    IntervalIntegrable f volume a b ∧ (∫ r in a..b, f r) = (b - a) * c := by
  have he : f =ᵐ[volume.restrict (Ico a b)] (fun _ => c) :=
    (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall h)
  have he' : f =ᵐ[volume.restrict (Ioc a b)] (fun _ => c) := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact he
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (integrable_const c).congr he'.symm
  · simp [Ioc_eq_empty hab.not_gt]
  · rw [intervalIntegral.integral_of_le hab, integral_congr_ae he',
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]

/-- The centered piecewise-constant height in unscaled diagonal coordinates. -/
@[expose] noncomputable def affineCellHeightV2_1 (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (t : DiagonalPoint) : ℝ :=
  quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord (⌊t.1⌋, ⌊t.2⌋))

/-- The centered surface is the unit diagonal translate average of the cell height. -/
theorem quantitativeCoordinateChangeG_eq_diagonalAverageV2_1
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (t : DiagonalPoint) :
    quantitativeCoordinateChangeG ν M t =
      ∫ r in (0 : ℝ)..1, affineCellHeightV2_1 ν M (t + (r, r)) := by
  let x : HexCoord := (⌊t.1⌋, ⌊t.2⌋)
  let u : ℝ := t.1 - x.1
  let v : ℝ := t.2 - x.2
  let H : HexCoord → ℝ := fun q => quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord q)
  let f : ℝ → ℝ := fun r => affineCellHeightV2_1 ν M (t + (r, r))
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.floor_le _)
  have hv : 0 ≤ v := sub_nonneg.mpr (Int.floor_le _)
  have hu' : u < 1 := Int.fract_lt_one _
  have hv' : v < 1 := Int.fract_lt_one _
  have ht : ((x.1 : ℝ) + u, (x.2 : ℝ) + v) = t := by
    apply Prod.ext <;> simp [u, v]
  change quantitativeCoordinateChangeG ν M t = ∫ r in (0 : ℝ)..1, f r
  by_cases huv : v ≤ u
  · have h₀ := intervalIntegrable_eq_const_on_Ico (f := f) (c := H x)
        (a := 0) (b := 1 - u) (by linarith) (fun r hr => by
      have h₁ := floor_shift_before (x := t.1) hr.1 hr.2
      have h₂ := floor_shift_before (x := t.2) hr.1
        (show r < 1 - v by linarith [hr.2])
      simp [f, affineCellHeightV2_1, H, x, h₁, h₂])
    have h₁ := intervalIntegrable_eq_const_on_Ico (f := f) (c := H (x.1 + 1, x.2))
        (a := 1 - u) (b := 1 - v) (by linarith) (fun r hr => by
      have he := floor_shift_after (x := t.1) (show r < 1 by linarith [hr.2]) hr.1
      have hn := floor_shift_before (x := t.2) (show 0 ≤ r by linarith [hr.1]) hr.2
      simp [f, affineCellHeightV2_1, H, x, he, hn])
    have h₂ := intervalIntegrable_eq_const_on_Ico (f := f) (c := H (x.1 + 1, x.2 + 1))
        (a := 1 - v) (b := 1) (by linarith) (fun r hr => by
      have he := floor_shift_after (x := t.1) hr.2 (show 1 - u ≤ r by linarith [hr.1])
      have hn := floor_shift_after (x := t.2) hr.2 hr.1
      simp [f, affineCellHeightV2_1, H, x, he, hn])
    rw [← intervalIntegral.integral_add_adjacent_intervals (h₀.1.trans h₁.1) h₂.1,
      ← intervalIntegral.integral_add_adjacent_intervals h₀.1 h₁.1, h₀.2, h₁.2, h₂.2, ← ht]
    have h := centeredHeight_barycentric ν M x true u v hu hu'.le hv hv'.le huv
    simp only [↓reduceIte, add_zero, max_eq_left huv, min_eq_right huv] at h
    rw [h]
    change _ * H x + _ * H (x.1 + 1, x.2) + _ * H (x.1 + 1, x.2 + 1) = _
    ring
  · have huv' := le_of_not_ge huv
    have h₀ := intervalIntegrable_eq_const_on_Ico (f := f) (c := H x)
        (a := 0) (b := 1 - v) (by linarith) (fun r hr => by
      have h₁ := floor_shift_before (x := t.1) hr.1
        (show r < 1 - u by linarith [hr.2])
      have h₂ := floor_shift_before (x := t.2) hr.1 hr.2
      simp [f, affineCellHeightV2_1, H, x, h₁, h₂])
    have h₁ := intervalIntegrable_eq_const_on_Ico (f := f) (c := H (x.1, x.2 + 1))
        (a := 1 - v) (b := 1 - u) (by linarith) (fun r hr => by
      have he := floor_shift_before (x := t.1) (show 0 ≤ r by linarith [hr.1]) hr.2
      have hn := floor_shift_after (x := t.2) (show r < 1 by linarith [hr.2]) hr.1
      simp [f, affineCellHeightV2_1, H, x, he, hn])
    have h₂ := intervalIntegrable_eq_const_on_Ico (f := f) (c := H (x.1 + 1, x.2 + 1))
        (a := 1 - u) (b := 1) (by linarith) (fun r hr => by
      have he := floor_shift_after (x := t.1) hr.2 hr.1
      have hn := floor_shift_after (x := t.2) hr.2 (show 1 - v ≤ r by linarith [hr.1])
      simp [f, affineCellHeightV2_1, H, x, he, hn])
    rw [← intervalIntegral.integral_add_adjacent_intervals (h₀.1.trans h₁.1) h₂.1,
      ← intervalIntegral.integral_add_adjacent_intervals h₀.1 h₁.1, h₀.2, h₁.2, h₂.2, ← ht]
    have h := centeredHeight_barycentric ν M x false u v hu hu'.le hv hv'.le huv'
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, max_eq_right huv', min_eq_left huv'] at h
    rw [h]
    change _ * H x + _ * H (x.1, x.2 + 1) + _ * H (x.1 + 1, x.2 + 1) = _
    ring

end TiltedIsing.V2

end
