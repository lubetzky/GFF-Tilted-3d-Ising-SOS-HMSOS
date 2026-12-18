-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringNode

import Mathlib.Tactic

/-! # Finite-cell bridge from the physical integral to the frozen pairing

This module assembles the frozen `testPairing` cell formula with the physical unit-cell
decomposition. The remaining periodic contribution is exactly the centered sawtooth correction
(§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ContDiff

noncomputable section

/-- If the scaled test vanishes on every cell outside a finite set and the constant cell averages
sum to zero, the difference between the physical base integral and the frozen centered pairing is
exactly the finite sum of periodic cell corrections. The compact-support centering estimate
`st_cc_center` uses this bridge with the cell cover supplied by the support of `F`.
-/
theorem coordinateChangePhysicalBaseIntegral_sub_testPairing_eq_periodicCellSum
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    (F : DiagonalPoint → ℝ) (C : Finset (ℤ × ℤ))
    (hF : Continuous F) (hcompact : HasCompactSupport F)
    (hcellzero : ∀ z, z ∉ C → ∀ u ∈ coordinateChangePhysicalUnitCell z,
      F (coordinateChangeRescale (k : ℝ) u) = 0)
    (hcellMeanZero : ∑ z ∈ C,
      ∫ u in coordinateChangePhysicalUnitCell z,
        F (coordinateChangeRescale (k : ℝ) u) = 0) :
    coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
        TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
          (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) =
      ((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ C, coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ)
          (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2)
          (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) F := by
  let α := coordinateChangeAlpha L
  let θ₁ := lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2
  let θ₂ := lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2
  let fscaled : DiagonalPoint → ℝ := fun u => F (coordinateChangeRescale (k : ℝ) u)
  let baseCell : (ℤ × ℤ) → ℝ := fun z =>
    ∫ u in coordinateChangePhysicalUnitCell z,
      ((physicalPalmReferenceHeight M z : ℝ) +
        (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2) * fscaled u
  let meanCell : (ℤ × ℤ) → ℝ := fun z =>
    ∫ u in coordinateChangePhysicalUnitCell z, fscaled u
  let cornerCell : (ℤ × ℤ) → ℝ := fun z =>
    ((physicalPalmReferenceHeight M z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ)) *
      meanCell z
  let pairingCell : (ℤ × ℤ) → ℝ := fun z =>
    ((physicalPalmReferenceHeight M z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ)) *
      coordinateChangePhysicalHeightCellTestIntegral k (coordinateChangeProductTest F) z
  let correctionCell : (ℤ × ℤ) → ℝ := fun z =>
    coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ) θ₁ θ₂ F
  let average : ℝ := (θ₁ + θ₂) / 2
  have hden : 1 - α.1 - α.2 = lozengeOrientationDensity L 2 := by
    dsimp [α, coordinateChangeAlpha]
    have hsum := lozengeOrientationDensity_sum L
    linarith
  have hratio₁ : α.1 / (1 - α.1 - α.2) = θ₁ := by
    dsimp [α, θ₁, coordinateChangeAlpha]
    have hsum := lozengeOrientationDensity_sum L
    have hden' : 1 - lozengeOrientationDensity L 0 -
        lozengeOrientationDensity L 1 = lozengeOrientationDensity L 2 := by linarith
    rw [hden']
  have hratio₂ : α.2 / (1 - α.1 - α.2) = θ₂ := by
    dsimp [α, θ₂, coordinateChangeAlpha]
    have hsum := lozengeOrientationDensity_sum L
    have hden' : 1 - lozengeOrientationDensity L 0 -
        lozengeOrientationDensity L 1 = lozengeOrientationDensity L 2 := by linarith
    rw [hden']
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast k.pos
  have hbaseDecomp :
      coordinateChangePhysicalBaseIntegral M α F (k : ℝ) =
        ((k : ℝ)⁻¹) ^ 2 * ∑' z : ℤ × ℤ, baseCell z := by
    unfold coordinateChangePhysicalBaseIntegral
    rw [coordinateChangePhysicalBaseIntegral_eq_tsum_unitCells M α F (k : ℝ)
      hF hcompact hkpos]
  have hpairDecomp :
      TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
        (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) =
        ∑' z : ℤ × ℤ, pairingCell z := by
    rw [coordinateChangePalm_testPairing_cellwise]
  have hmeanZero (z : ℤ × ℤ) (hz : z ∉ C) : meanCell z = 0 := by
    dsimp [meanCell, fscaled]
    calc
      ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u) =
        ∫ u in coordinateChangePhysicalUnitCell z, (0 : ℝ) := by
          apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
          intro u hu
          exact hcellzero z hz u hu
      _ = 0 := by simp
  have hbaseZero (z : ℤ × ℤ) (hz : z ∉ C) : baseCell z = 0 := by
    dsimp [baseCell, fscaled]
    calc
      ∫ u in coordinateChangePhysicalUnitCell z,
          ((physicalPalmReferenceHeight M z : ℝ) +
            (α.1 / (1 - α.1 - α.2)) * u.1 +
            (α.2 / (1 - α.1 - α.2)) * u.2) *
              F (coordinateChangeRescale (k : ℝ) u) =
        ∫ u in coordinateChangePhysicalUnitCell z, (0 : ℝ) := by
          apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
          intro u hu
          simp [hcellzero z hz u hu]
      _ = 0 := by simp
  have hpairingZero (z : ℤ × ℤ) (hz : z ∉ C) : pairingCell z = 0 := by
    dsimp [pairingCell]
    rw [coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell]
    simp [meanCell, fscaled, hmeanZero z hz]
  have hcorrectionZero (z : ℤ × ℤ) (hz : z ∉ C) : correctionCell z = 0 := by
    dsimp [correctionCell, coordinateChangePeriodicCellCorrection]
    calc
      ∫ u in coordinateChangePhysicalUnitCell (z.1, z.2),
          (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2) *
              F (u.1 / (k : ℝ), u.2 / (k : ℝ)) =
        ∫ u in coordinateChangePhysicalUnitCell z, (0 : ℝ) := by
          apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
          intro u hu
          change (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2) *
              F (coordinateChangeRescale (k : ℝ) u) = 0
          rw [hcellzero z hz u hu]
          ring
      _ = 0 := by simp
  have hbaseFinite :
      coordinateChangePhysicalBaseIntegral M α F (k : ℝ) =
        ((k : ℝ)⁻¹) ^ 2 * ∑ z ∈ C, baseCell z := by
    rw [hbaseDecomp, tsum_eq_sum (fun z hz => hbaseZero z hz)]
  have hpairFinite :
      TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
        (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) =
        ∑ z ∈ C, pairingCell z := by
    rw [hpairDecomp, tsum_eq_sum (fun z hz => hpairingZero z hz)]
  have hcellFormula (z : ℤ × ℤ) :
      baseCell z = (cornerCell z + average * meanCell z) + correctionCell z := by
    let S := coordinateChangePhysicalUnitCell z
    let c := (physicalPalmReferenceHeight M z : ℝ) +
      θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) + average
    have hsplit := coordinateChangePhysicalCell_periodicAverage_split
      (physicalPalmReferenceHeight M) z θ₁ θ₂ (k : ℝ) F
    have hFcontinuous : Continuous fscaled := by
      dsimp [fscaled]
      change Continuous (fun u : DiagonalPoint =>
        F (u.1 / (k : ℝ), u.2 / (k : ℝ)))
      fun_prop
    obtain ⟨B, hB⟩ := hF.bounded_above_of_compact_support hcompact
    have hfinite : volume S ≠ ⊤ := by
      change volume (Set.Ico (z.1 : ℝ) ((z.1 : ℝ) + 1) ×ˢ
        Set.Ico (z.2 : ℝ) ((z.2 : ℝ) + 1)) ≠ ⊤
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Ico]
    have hFint : IntegrableOn fscaled S (volume : Measure DiagonalPoint) := by
      apply volume.integrableOn_of_bounded hfinite hFcontinuous.measurable.aestronglyMeasurable
      filter_upwards with u
      rw [Real.norm_eq_abs]
      simpa [fscaled] using hB (coordinateChangeRescale (k : ℝ) u)
    have hconstInt : IntegrableOn (fun u => c * fscaled u) S
        (volume : Measure DiagonalPoint) := hFint.const_mul c
    have hpieces := coordinateChangePeriodicCellCorrection_integrable
      z.1 z.2 (k : ℝ) F hF hcompact
    have hcorInt : IntegrableOn
        (fun u : DiagonalPoint =>
          (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2) * fscaled u) S
        (volume : Measure DiagonalPoint) := by
      have h1 := hpieces.1.const_mul θ₁
      have h2 := hpieces.2.const_mul θ₂
      have heq : (fun u : DiagonalPoint =>
          (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2) * fscaled u) =
        fun u => θ₁ * (coordinateChangePeriodicSawtooth u.1 * fscaled u) +
          θ₂ * (coordinateChangePeriodicSawtooth u.2 * fscaled u) := by
        funext u
        dsimp [fscaled]
        ring
      rw [heq]
      exact h1.add h2
    have hsplitPoint (u : DiagonalPoint) :
        (c + (θ₁ * coordinateChangePeriodicSawtooth u.1 +
          θ₂ * coordinateChangePeriodicSawtooth u.2)) * fscaled u =
        c * fscaled u +
          (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2) * fscaled u := by ring
    have hsplitIntegral :
        (∫ u in S, (c + (θ₁ * coordinateChangePeriodicSawtooth u.1 +
          θ₂ * coordinateChangePeriodicSawtooth u.2)) * fscaled u) =
        (∫ u in S, c * fscaled u) +
          ∫ u in S, (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2) * fscaled u := by
      rw [← integral_add hconstInt hcorInt]
      apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
      intro u hu
      exact hsplitPoint u
    have hconstIntegral : (∫ u in S, c * fscaled u) = c * meanCell z := by
      dsimp [S, meanCell, fscaled]
      rw [integral_const_mul]
    have hcorIntegral :
        (∫ u in S, (θ₁ * coordinateChangePeriodicSawtooth u.1 +
          θ₂ * coordinateChangePeriodicSawtooth u.2) * fscaled u) = correctionCell z := by
      rfl
    calc
      baseCell z =
          ∫ u in S, (c + (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2)) * fscaled u := by
        simpa [baseCell, S, fscaled, c, average, hratio₁, hratio₂] using hsplit
      _ = _ := by rw [hsplitIntegral, hconstIntegral, hcorIntegral]; dsimp [c, average, cornerCell]; ring
  have hsumFormula :
      ∑ z ∈ C, baseCell z =
        ∑ z ∈ C, cornerCell z + average * (∑ z ∈ C, meanCell z) +
          ∑ z ∈ C, correctionCell z := by
    calc
      ∑ z ∈ C, baseCell z =
          ∑ z ∈ C, ((cornerCell z + average * meanCell z) + correctionCell z) := by
            apply Finset.sum_congr rfl
            intro z hz
            exact hcellFormula z
      _ = (∑ z ∈ C, cornerCell z) +
          average * (∑ z ∈ C, meanCell z) + ∑ z ∈ C, correctionCell z := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hpairTerm (z : ℤ × ℤ) :
      pairingCell z = ((k : ℝ)⁻¹) ^ 2 * cornerCell z := by
    dsimp [pairingCell, cornerCell, meanCell, fscaled]
    rw [coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell]
    ring
  have hpairSum :
      ∑ z ∈ C, pairingCell z = ((k : ℝ)⁻¹) ^ 2 * ∑ z ∈ C, cornerCell z := by
    calc
      ∑ z ∈ C, pairingCell z =
          ∑ z ∈ C, ((k : ℝ)⁻¹) ^ 2 * cornerCell z := by
            apply Finset.sum_congr rfl
            intro z hz
            exact hpairTerm z
      _ = _ := by rw [Finset.mul_sum]
  rw [hbaseFinite, hpairFinite, hpairSum, hsumFormula, hcellMeanZero]
  ring

/-! ### HELPER Statement — finite-cell centering bridge

`coordinateChangePhysicalBaseIntegral_sub_testPairing_eq_periodicCellSum` states, verbatim:

```lean
theorem coordinateChangePhysicalBaseIntegral_sub_testPairing_eq_periodicCellSum
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    (F : DiagonalPoint → ℝ) (C : Finset (ℤ × ℤ))
    (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F)
    (hcellzero : ∀ z, z ∉ C → ∀ u ∈ coordinateChangePhysicalUnitCell z,
      F (coordinateChangeRescale (k : ℝ) u) = 0)
    (hcellMeanZero : ∑ z ∈ C,
      ∫ u in coordinateChangePhysicalUnitCell z,
        F (coordinateChangeRescale (k : ℝ) u) = 0) :
    coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
        TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
          (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) =
      ((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ C, coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ)
          (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2)
          (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) F
```

- The Palm law, physical matching, and integer scale are `L`, `M`, and `k`.
- `hcellzero` records finite support in the chosen cell set `C`; `hcellMeanZero` is the cellwise cancellation of the constant average from the zero-integral source test.
- The left side is the physical base integral minus the frozen centered physical-height pairing.
- The right side is the finite sum of centered periodic corrections.
- Source: §6.1 [`sec:quantitative-coordinate-change`]. -/

end

end TiltedIsing.Impl.Transfer

