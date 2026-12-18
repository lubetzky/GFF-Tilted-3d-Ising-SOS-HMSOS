-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeGeometry

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import TiltedIsing.Impl.Tetris.Sorting

/-!
# Fiber integration of the signed-volume region

The one-dimensional Fubini calculation in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. Along a chart line, the occupied and reference half-spaces have thresholds
`g(t)` and `0`; their difference is supported between those thresholds, and integrating it
against a compactly supported test gives the oriented interval integral.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- Integrating the difference of two lower-half-line indicators against a compactly supported
continuous function gives the oriented interval integral between their thresholds. This is the
fiberwise signed-volume identity used in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem integral_iio_indicator_sub_eq_interval
    (f : ℝ → ℝ) (hf : Continuous f) (hcompact : HasCompactSupport f)
    (a b : ℝ) :
    ∫ r, ((Set.Iio b).indicator f r - (Set.Iio a).indicator f r) =
      ∫ r in a..b, f r := by
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcompact
  have hleft : Integrable ((Set.Iio b).indicator f) volume :=
    hfi.indicator measurableSet_Iio
  have hright : Integrable ((Set.Iio a).indicator f) volume :=
    hfi.indicator measurableSet_Iio
  rw [integral_sub hleft hright]
  rw [integral_indicator measurableSet_Iio, integral_indicator measurableSet_Iio]
  exact intervalIntegral.integral_Iio_sub_Iio' hfi.integrableOn hfi.integrableOn

/-- The vertical integral of the difference between the physical and reference half-space
indicators is their signed height difference. This is the fixed-physical-base calculation in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem integral_iio_const_indicator_sub
    (a b c : ℝ) :
    ∫ z, ((Set.Iio b).indicator (fun _ : ℝ => c) z -
      (Set.Iio a).indicator (fun _ : ℝ => c) z) = (b - a) * c := by
  by_cases hab : a ≤ b
  · have hfun : (fun z : ℝ =>
        (Set.Iio b).indicator (fun _ : ℝ => c) z -
          (Set.Iio a).indicator (fun _ : ℝ => c) z) =
        (Set.Ico a b).indicator (fun _ : ℝ => c) := by
      funext z
      by_cases hzb : z < b
      · by_cases hza : z < a
        · have hzI : z ∉ Set.Ico a b := by simp [Set.mem_Ico, hza]
          simp [Set.indicator, Set.mem_Iio, hzb, hza, hzI]
        · have hzI : z ∈ Set.Ico a b := ⟨le_of_not_gt hza, hzb⟩
          simp [Set.indicator, Set.mem_Iio, hzb, hza, hzI]
      · have hza : ¬ z < a := not_lt_of_ge (hab.trans (le_of_not_gt hzb))
        have hzI : z ∉ Set.Ico a b := by simp [Set.mem_Ico, hzb]
        simp [Set.indicator, Set.mem_Iio, hzb, hza, hzI]
    rw [hfun, integral_indicator_const _ measurableSet_Ico]
    simp [measureReal_def, Real.volume_Ico, hab]
  · have hba : b ≤ a := le_of_not_ge hab
    have hfun : (fun z : ℝ =>
        (Set.Iio b).indicator (fun _ : ℝ => c) z -
          (Set.Iio a).indicator (fun _ : ℝ => c) z) =
        (Set.Ico b a).indicator (fun _ : ℝ => -c) := by
      funext z
      by_cases hzb : z < b
      · have hza : z < a := lt_of_lt_of_le hzb hba
        have hzI : z ∉ Set.Ico b a := by simp [Set.mem_Ico, hzb]
        simp [Set.indicator, Set.mem_Iio, hzb, hza, hzI]
      · by_cases hza : z < a
        · have hzI : z ∈ Set.Ico b a := ⟨le_of_not_gt hzb, hza⟩
          simp [Set.indicator, Set.mem_Iio, hzb, hza, hzI]
        · have hzI : z ∉ Set.Ico b a := by simp [Set.mem_Ico, hza]
          simp [Set.indicator, Set.mem_Iio, hzb, hza, hzI]
    rw [hfun, integral_indicator_const _ measurableSet_Ico]
    simp [measureReal_def, Real.volume_Ico, hba]
    ring

/-- At a fixed physical base point, integrating the actual occupied-cell indicator minus the
limiting half-space indicator gives the signed height `φᵖᶜ(u)+θ·u` times the test value. This is
the physical vertical Fubini slice in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangePhysicalBase_signedHeight_slice
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ) (u : DiagonalPoint) :
    ∫ z,
      (matchingPhysicalOccupiedRegion M).indicator
        (fun _ => F (coordinateChangeRescale k u)) (u.1, u.2, z) -
      (if z + (α.1 / (1 - α.1 - α.2)) * u.1 +
          (α.2 / (1 - α.1 - α.2)) * u.2 < 0
        then F (coordinateChangeRescale k u) else 0) =
      ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
        (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2) * F (coordinateChangeRescale k u) := by
  classical
  let a : ℝ := -(α.1 / (1 - α.1 - α.2) * u.1 +
    α.2 / (1 - α.1 - α.2) * u.2)
  let b : ℝ := (physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ)
  let c : ℝ := F (coordinateChangeRescale k u)
  have hfun : (fun z : ℝ =>
      (matchingPhysicalOccupiedRegion M).indicator (fun _ => c) (u.1, u.2, z) -
      (if z + (α.1 / (1 - α.1 - α.2)) * u.1 +
          (α.2 / (1 - α.1 - α.2)) * u.2 < 0 then c else 0)) =
      (Set.Iio b).indicator (fun _ => c) - (Set.Iio a).indicator (fun _ => c) := by
    funext z
    have hpiece := matchingPhysicalOccupiedRegion_iff_piecewiseHeight M hgraph u z
    have href : z + (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2 < 0 ↔ z < a := by
      change (z + (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2 < 0) ↔
        z < -(α.1 / (1 - α.1 - α.2) * u.1 +
          α.2 / (1 - α.1 - α.2) * u.2)
      constructor <;> intro hz <;> linarith
    simp [Set.indicator, Set.mem_Iio, a, b, c, hpiece, href]
  rw [show (∫ z,
      (matchingPhysicalOccupiedRegion M).indicator
        (fun _ => F (coordinateChangeRescale k u)) (u.1, u.2, z) -
      (if z + (α.1 / (1 - α.1 - α.2)) * u.1 +
          (α.2 / (1 - α.1 - α.2) * u.2) < 0
        then F (coordinateChangeRescale k u) else 0)) =
      ∫ z, (Set.Iio b).indicator (fun _ => c) z - (Set.Iio a).indicator (fun _ => c) z by
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simpa [c] using congrFun hfun z)]
  rw [integral_iio_const_indicator_sub]
  dsimp [a, b, c]
  ring

/-- For a test evaluated along the horizontal chart direction `e=(1,1)`, the fixed-line
integrand is continuous. -/
theorem continuous_coordinateChangeLineTest
    (α t : DiagonalPoint) (F : DiagonalPoint → ℝ) (hF : Continuous F) (k : ℝ) :
    Continuous (fun r => F (coordinateChangeRescale k
      (coordinateChangePhysicalBase α t r))) := by
  have hmap : Continuous (fun r : ℝ =>
      coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
    simp only [coordinateChangeRescale]
    fun_prop
  exact hF.comp hmap

/-- On a fixed chart line, the actual physical signed indicator agrees almost everywhere with
the interval from `0` to `g(t)`. This combines the half-open-cell graph identification with the
reference-halfspace conversion. The exceptional graph point is a singleton and has zero
Lebesgue measure. -/
theorem coordinateChangePhysicalChart_lineSection_ae
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α t : DiagonalPoint) (hρ : 0 < 1 - α.1 - α.2) :
    (fun r : ℝ =>
      (if (coordinateChangePhysicalChart α t r).2.2 <
          (physicalPalmReferenceHeight M
            (⌊(coordinateChangePhysicalChart α t r).1⌋,
              ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ)
        then (1 : ℝ) else 0) -
      (if (coordinateChangePhysicalChart α t r).2.2 +
          (α.1 / (1 - α.1 - α.2)) * (coordinateChangePhysicalChart α t r).1 +
          (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).2.1 < 0
        then (1 : ℝ) else 0)) =ᵐ[volume]
      (fun r => (Set.Iio (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)).indicator
        (fun _ => 1) r - (Set.Iio (0 : ℝ)).indicator (fun _ => 1) r) := by
  let g := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  have hnull : volume ({g} : Set ℝ) = 0 := by simp
  have hbad : {r : ℝ | ¬ r ≠ g} = {g} := by ext r; simp
  filter_upwards [ae_iff.mpr (by rw [hbad]; exact hnull)] with r hr
  have hneq : r ≠ diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 := by
    simpa using hr
  have hocc := coordinateChangePhysicalChart_occupied_iff_piecewiseHeight
    M hgraph α t r hneq
  have href := coordinateChangePhysicalChart_referenceHalfspace α t r hρ
  simp only [Set.indicator, Set.mem_Iio]
  simp [hocc, href]

/-- Fiberwise signed-volume identity for the actual piecewise physical graph and its reference
plane. Under the chart, their indicators integrate to the oriented interval `0..g(t)` with the
test evaluated at `At+er` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangePhysicalChart_lineIntegral
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α t : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : Continuous F)
    (hcompact : HasCompactSupport (fun r : ℝ => F (coordinateChangeRescale k
      (coordinateChangePhysicalBase α t r))) )
    (hρ : 0 < 1 - α.1 - α.2) :
    ∫ r,
      (if (coordinateChangePhysicalChart α t r).2.2 <
          (physicalPalmReferenceHeight M
            (⌊(coordinateChangePhysicalChart α t r).1⌋,
              ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ)
        then F (coordinateChangeRescale k
          (coordinateChangePhysicalBase α t r)) else 0) -
      (if (coordinateChangePhysicalChart α t r).2.2 +
          (α.1 / (1 - α.1 - α.2)) * (coordinateChangePhysicalChart α t r).1 +
          (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).2.1 < 0
        then F (coordinateChangeRescale k
          (coordinateChangePhysicalBase α t r)) else 0) =
      ∫ r in (0 : ℝ)..
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
          F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
  let f : ℝ → ℝ := fun r =>
    F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r))
  let g : ℝ := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_coordinateChangeLineTest α t F hF k
  have hsource : (fun r : ℝ =>
      if (coordinateChangePhysicalChart α t r).2.2 <
          (physicalPalmReferenceHeight M
            (⌊(coordinateChangePhysicalChart α t r).1⌋,
              ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ)
        then f r else 0) =ᵐ[volume] (Set.Iio g).indicator f := by
    have hnull : volume ({g} : Set ℝ) = 0 := by simp
    have hbad : {r : ℝ | ¬ r ≠ g} = {g} := by ext r; simp
    filter_upwards [ae_iff.mpr (by rw [hbad]; exact hnull)] with r hr
    have hneq : r ≠ diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 := by
      simpa [g] using hr
    have hsource := coordinateChangePhysicalChart_occupied_iff_piecewiseHeight
      M hgraph α t r hneq
    by_cases h : (coordinateChangePhysicalChart α t r).2.2 <
        (physicalPalmReferenceHeight M
          (⌊(coordinateChangePhysicalChart α t r).1⌋,
            ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ)
    · have hrlt : r < g := by simpa [g] using hsource.mp h
      simp [Set.indicator, Set.mem_Iio, h, hrlt]
    · have hrnlt : ¬r < g := by
        intro hrlt
        exact h (hsource.mpr (by simpa [g] using hrlt))
      simp [Set.indicator, Set.mem_Iio, h, hrnlt]
  have href : (fun r : ℝ =>
      if (coordinateChangePhysicalChart α t r).2.2 +
          (α.1 / (1 - α.1 - α.2)) * (coordinateChangePhysicalChart α t r).1 +
          (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).2.1 < 0
        then f r else 0) = (Set.Iio (0 : ℝ)).indicator f := by
    funext r
    have hr := coordinateChangePhysicalChart_referenceHalfspace α t r hρ
    simp [Set.indicator, Set.mem_Iio, hr]
  have hsub : (fun r : ℝ =>
      (if (coordinateChangePhysicalChart α t r).2.2 <
          (physicalPalmReferenceHeight M
            (⌊(coordinateChangePhysicalChart α t r).1⌋,
              ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ)
        then f r else 0) -
      (if (coordinateChangePhysicalChart α t r).2.2 +
          (α.1 / (1 - α.1 - α.2)) * (coordinateChangePhysicalChart α t r).1 +
          (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).2.1 < 0
        then f r else 0)) =ᵐ[volume]
      (fun r => (Set.Iio g).indicator f r - (Set.Iio (0 : ℝ)).indicator f r) := by
    filter_upwards [hsource, Filter.Eventually.of_forall (fun r => congrFun href r)] with r h₁ h₂
    rw [h₁, h₂]
  calc
    _ = ∫ r, (Set.Iio g).indicator f r - (Set.Iio (0 : ℝ)).indicator f r :=
      integral_congr_ae hsub
    _ = ∫ r in (0 : ℝ)..g, f r :=
      integral_iio_indicator_sub_eq_interval f hf hcompact 0 g

/-- The canonical diagonal lift is continuous. The previously proved lift-geometry theorem
provides a continuous graph height; uniqueness of a graph over the diagonal projection identifies
it with `diagonalLiftHeight` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem diagonalLiftHeight_continuous_forVolume
    (M : PlaneHoneycombMatching) : Continuous (diagonalLiftHeight M) := by
  rcases positive_density_proper_lift_lift_geometry M with
    ⟨f, _, hrange, hf, _, _⟩
  have hEq : f = diagonalLiftHeight M := by
    funext t
    have hmem : diagonalGraphLift f t ∈ centeredMatchingSurface M := by
      rw [hrange]
      exact ⟨t, rfl⟩
    rw [centeredMatchingSurface_eq_range_diagonalLiftHeight M] at hmem
    rcases hmem with ⟨s, hs⟩
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    have h2 := congrFun hs 2
    have hst0 : t.1 = s.1 := by
      dsimp [diagonalGraphLift] at h0 h2
      linarith
    have hst1 : t.2 = s.2 := by
      dsimp [diagonalGraphLift] at h1 h2
      linarith
    have hst : t = s := Prod.ext hst0 hst1
    subst s
    exact h2.symm
  rw [← hEq]
  exact hf

/-- The graph of the diagonal boundary has zero product Lebesgue measure. Its vertical section
over each `t` is a singleton; continuity supplies measurability for the product-section theorem. -/
theorem diagonalLiftHeight_graph_null (M : PlaneHoneycombMatching)
    (α : DiagonalPoint) :
    ((volume : Measure DiagonalPoint).prod volume)
      {p : DiagonalPoint × ℝ |
        p.2 = diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2} = 0 := by
  let g : DiagonalPoint → ℝ := fun t =>
    diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  have hg : Continuous g := by
    change Continuous (fun t : DiagonalPoint =>
      diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2)
    have h1 : Continuous (fun t : DiagonalPoint => α.1 * t.1) :=
      continuous_const.mul continuous_fst
    have h2 : Continuous (fun t : DiagonalPoint => α.2 * t.2) :=
      continuous_const.mul continuous_snd
    exact ((diagonalLiftHeight_continuous_forVolume M).add h1).add h2
  have hset : MeasurableSet {p : DiagonalPoint × ℝ | p.2 = g p.1} := by
    exact measurableSet_eq_fun measurable_snd (hg.measurable.comp measurable_fst)
  have hset' : {p : DiagonalPoint × ℝ |
      p.2 = diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2} =
      {p | p.2 = g p.1} := by ext p; simp [g]
  rw [hset', Measure.measure_prod_null hset]
  filter_upwards [] with t
  simp [g]

/-- On the full product chart, the physical signed indicator is almost everywhere the difference
of the two half-line indicators with thresholds `g(t)` and `0`. This is the product-a.e. form
needed to use the Jacobian-one change of variables and Fubini in the proof of Proposition 6.6 [`prop:physical-height-transfer`]. -/
theorem coordinateChangePhysicalChart_signedRegion_pullback_ae
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (hρ : 0 < 1 - α.1 - α.2) :
    (fun p : DiagonalPoint × ℝ =>
      (if (coordinateChangePhysicalChart α p.1 p.2).2.2 <
          (physicalPalmReferenceHeight M
            (⌊(coordinateChangePhysicalChart α p.1 p.2).1⌋,
              ⌊(coordinateChangePhysicalChart α p.1 p.2).2.1⌋) : ℝ)
        then (1 : ℝ) else 0) -
      (if (coordinateChangePhysicalChart α p.1 p.2).2.2 +
          (α.1 / (1 - α.1 - α.2)) * (coordinateChangePhysicalChart α p.1 p.2).1 +
          (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α p.1 p.2).2.1 < 0
        then (1 : ℝ) else 0)) =ᵐ[(volume : Measure DiagonalPoint).prod volume]
      (fun p => (if p.2 < diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2
          then (1 : ℝ) else 0) - (if p.2 < 0 then 1 else 0)) := by
  let g : DiagonalPoint → ℝ := fun t =>
    diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  have hnull : ((volume : Measure DiagonalPoint).prod volume)
      {p : DiagonalPoint × ℝ | p.2 = g p.1} = 0 := by
    simpa [g] using diagonalLiftHeight_graph_null M α
  have hbad : {p : DiagonalPoint × ℝ | ¬ p.2 ≠ g p.1} =
      {p | p.2 = g p.1} := by ext p; simp
  filter_upwards [ae_iff.mpr (by rw [hbad]; exact hnull)] with p hp
  have hneq : p.2 ≠ diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2 := by
    simpa [g] using hp
  have hsource := coordinateChangePhysicalChart_occupied_iff_piecewiseHeight
    M hgraph α p.1 p.2 hneq
  have href := coordinateChangePhysicalChart_referenceHalfspace α p.1 p.2 hρ
  simp [hsource, href]

/-! ### Statement — fiberwise signed-volume helpers

`integral_iio_indicator_sub_eq_interval`, verbatim:

```lean
theorem integral_iio_indicator_sub_eq_interval
    (f : ℝ → ℝ) (hf : Continuous f) (hcompact : HasCompactSupport f)
    (a b : ℝ) :
    ∫ r, ((Set.Iio b).indicator f r - (Set.Iio a).indicator f r) =
      ∫ r in a..b, f r
```

- The two half-space thresholds are `b` and `a`; their signed difference integrates over the oriented interval `a..b`.
- Continuity and compact support of the test function make both half-line indicators integrable after subtraction.
- The physical threshold is `g(t)=f(t)+α·t`: `coordinateChangePhysicalChart_occupied_iff_piecewiseHeight`.
- The reference threshold is zero: `coordinateChangePhysicalChart_referenceHalfspace`.
- The cell-boundary exception lies at one `r` value on each fixed line and is negligible for the one-dimensional integral.
- This is the fiber calculation in the proof of Proposition 6.6 [`prop:physical-height-transfer`]; it does not by itself give the global product-integrability/Fubini assembly.

`coordinateChangePhysicalBase_signedHeight_slice`, verbatim:

```lean
theorem coordinateChangePhysicalBase_signedHeight_slice
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ) (u : DiagonalPoint) :
    ∫ z,
      (matchingPhysicalOccupiedRegion M).indicator
        (fun _ => F (coordinateChangeRescale k u)) (u.1, u.2, z) -
      (if z + (α.1 / (1 - α.1 - α.2)) * u.1 +
          (α.2 / (1 - α.1 - α.2)) * u.2 < 0
        then F (coordinateChangeRescale k u) else 0) =
      ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
        (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2) * F (coordinateChangeRescale k u)
```

- The physical occupied side is the actual half-open-cell union `matchingPhysicalOccupiedRegion M`; `hgraph` identifies it with `z < φᵖᶜ(u)` via `matchingPhysicalOccupiedRegion_iff_piecewiseHeight`.
- The limiting-plane side is `z + θ·u < 0`, with `θ=α/ρ₃`.
- The signed difference integrates to the graph-height difference on the whole real line, including when that difference is negative.
- This proves the vertical line integral used to obtain the base-plane form `I_k(F)`; combining it with the chart-line integral still requires the global product-integrability argument.

`coordinateChangePhysicalChart_lineIntegral`, verbatim:

```lean
theorem coordinateChangePhysicalChart_lineIntegral
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α t : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : Continuous F)
    (hcompact : HasCompactSupport (fun r : ℝ => F (coordinateChangeRescale k
      (coordinateChangePhysicalBase α t r))) )
    (hρ : 0 < 1 - α.1 - α.2) :
    ∫ r,
      (if (coordinateChangePhysicalChart α t r).2.2 <
          (physicalPalmReferenceHeight M
            (⌊(coordinateChangePhysicalChart α t r).1⌋,
              ⌊(coordinateChangePhysicalChart α t r).2.1⌋) : ℝ)
        then F (coordinateChangeRescale k
          (coordinateChangePhysicalBase α t r)) else 0) -
      (if (coordinateChangePhysicalChart α t r).2.2 +
          (α.1 / (1 - α.1 - α.2)) * (coordinateChangePhysicalChart α t r).1 +
          (α.2 / (1 - α.1 - α.2)) *
            (coordinateChangePhysicalChart α t r).2.1 < 0
        then F (coordinateChangeRescale k
          (coordinateChangePhysicalBase α t r)) else 0) =
      ∫ r in (0 : ℝ)..(diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
        F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r))
```

- The first indicator is the explicit `z < φ(⌊u⌋)` test; the second is `z + θ·u < 0`.
- The proof uses `coordinateChangePhysicalChart_occupied_iff_piecewiseHeight` off the graph and `coordinateChangePhysicalChart_referenceHalfspace` everywhere.
- The compact-support premise is only on each fixed chart fiber. The source-level global theorem must derive the full product integrability from the compact physical support and finite heights on the finitely many cells.
-/

end TiltedIsing.Impl.Transfer

end
