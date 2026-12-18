-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringPairing

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Source centering estimate

The compact support of a test meets `O(k²)` half-open lattice cells after scaling. On each
cell the zero-mean periodic sawtooth correction is bounded by the C¹ modulus times `k⁻¹`.
The scaled cell Jacobian is `k⁻²`, so the total correction is `O(k⁻¹)` as in
§6.1 [`sec:quantitative-coordinate-change`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ContDiff

noncomputable section

/-- Compact support places every scaled nonzero test cell in the finite rectangular cover. -/
private theorem coordinateChange_scaledTest_cellzero_outside_cover
    (k : ℕ+) (F : DiagonalPoint → ℝ)
    (R : ℕ) (hR : ∀ x ∈ tsupport F, ‖x‖ ≤ (R : ℝ)) :
    ∀ z, z ∉ coordinateChangeSupportCellCover R k →
      ∀ u ∈ coordinateChangePhysicalUnitCell z,
        F (coordinateChangeRescale (k : ℝ) u) = 0 := by
  intro z hz u hu
  by_contra hne
  have hts : coordinateChangeRescale (k : ℝ) u ∈ tsupport F :=
    subset_tsupport F (by simpa [Function.mem_support] using hne)
  have hn := hR _ hts
  have hx₁ : |(coordinateChangeRescale (k : ℝ) u).1| ≤ (R : ℝ) := by
    have hproj := (norm_fst_le (coordinateChangeRescale (k : ℝ) u)).trans hn
    simpa [Real.norm_eq_abs] using hproj
  have hx₂ : |(coordinateChangeRescale (k : ℝ) u).2| ≤ (R : ℝ) := by
    have hproj := (norm_snd_le (coordinateChangeRescale (k : ℝ) u)).trans hn
    simpa [Real.norm_eq_abs] using hproj
  rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast k.property
  have hrescale₁ : (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).1 = u.1 := by
    simp only [coordinateChangeRescale]
    field_simp
  have hrescale₂ : (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).2 = u.2 := by
    simp only [coordinateChangeRescale]
    field_simp
  have hcell₁ : (z.1 : ℝ) ≤ (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).1 ∧
      (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).1 < (z.1 : ℝ) + 1 := by
    simpa [hrescale₁] using hu₁
  have hcell₂ : (z.2 : ℝ) ≤ (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).2 ∧
      (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).2 < (z.2 : ℝ) + 1 := by
    simpa [hrescale₂] using hu₂
  exact hz (coordinateChange_scaledSupportCell_mem_cover R k hx₁ hx₂ hcell₁ hcell₂)

/-- Scaling a smooth compactly supported zero-mean test preserves compact support and zero mean.
The Haar change of variables contributes the expected two-dimensional factor `k²`.
-/
private theorem coordinateChange_rescaledTest_integral_zero
    (k : ℕ+) (F : DiagonalPoint → ℝ) (hzero : ∫ x, F x = 0) :
    ∫ u : DiagonalPoint, F (coordinateChangeRescale (k : ℝ) u) = 0 := by
  have hscale (u : DiagonalPoint) :
      coordinateChangeRescale (k : ℝ) u = ((k : ℝ)⁻¹) • u := by
    ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [show (fun u : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) u)) =
      fun u => F (((k : ℝ)⁻¹) • u) by funext u; rw [hscale]]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) F ((k : ℝ)⁻¹)
    (hR := inv_nonneg.mpr (by exact_mod_cast (Nat.zero_le k)))]
  simp [hzero]

/-- For one test whose compact support lies in the fixed box of radius `R`, the centered physical
base integral differs from the frozen Palm centered pairing by `O(k⁻¹ Ctest)`. -/
private theorem coordinateChange_center_bound_for_test
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (hF : Continuous F)
    (hcompact : HasCompactSupport F) (hzero : ∫ x, F x = 0)
    (Ctest : ℝ) (hCtest : 0 ≤ Ctest)
    (hLip : ∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|)
    (R : ℕ) (hRbound : ∀ x ∈ tsupport F, ‖x‖ ≤ (R : ℝ)) :
    ∀ k : ℕ+,
      |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
        TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
          (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)| ≤
        (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
          |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
          (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
  intro k
  let C := coordinateChangeSupportCellCover R (k : ℕ)
  have hcellzero : ∀ z, z ∉ C → ∀ u ∈ coordinateChangePhysicalUnitCell z,
      F (coordinateChangeRescale (k : ℝ) u) = 0 :=
    coordinateChange_scaledTest_cellzero_outside_cover k F R hRbound
  have hscaledCont : Continuous (fun u : DiagonalPoint =>
      F (coordinateChangeRescale (k : ℝ) u)) := by
    change Continuous (fun u : DiagonalPoint => F (u.1 / (k : ℝ), u.2 / (k : ℝ)))
    exact hF.comp (by fun_prop)
  have hscaledCompact : HasCompactSupport
      (fun u : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) u)) := by
    have hmap : coordinateChangeRescale (k : ℝ) = fun u => ((k : ℝ)⁻¹) • u := by
      funext u
      ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]
    rw [hmap]
    exact hcompact.comp_smul (by positivity)
  have hscaledZero : ∫ u : DiagonalPoint,
      F (coordinateChangeRescale (k : ℝ) u) = 0 :=
    coordinateChange_rescaledTest_integral_zero k F hzero
  have hcellMeanZero : ∑ z ∈ C,
      ∫ u in coordinateChangePhysicalUnitCell z,
        F (coordinateChangeRescale (k : ℝ) u) = 0 := by
    have hpartition := coordinateChange_integral_eq_tsum_unitCells
      (fun u : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) u))
      hscaledCont hscaledCompact
    have hzint (z : ℤ × ℤ) (hz : z ∉ C) :
        ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u) = 0 := by
      calc
        ∫ u in coordinateChangePhysicalUnitCell z,
            F (coordinateChangeRescale (k : ℝ) u) =
          ∫ u in coordinateChangePhysicalUnitCell z, (0 : ℝ) := by
            apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
            intro u hu
            exact hcellzero z hz u hu
        _ = 0 := by simp
    have htsum : (∑' z : ℤ × ℤ,
        ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u)) = ∑ z ∈ C,
        ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u) :=
      tsum_eq_sum (fun z hz => hzint z hz)
    calc
      ∑ z ∈ C, ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u) =
        ∑' z : ℤ × ℤ,
          ∫ u in coordinateChangePhysicalUnitCell z,
            F (coordinateChangeRescale (k : ℝ) u) := htsum.symm
      _ = ∫ u : DiagonalPoint, F (coordinateChangeRescale (k : ℝ) u) := hpartition.symm
      _ = 0 := hscaledZero
  have hbridge := coordinateChangePhysicalBaseIntegral_sub_testPairing_eq_periodicCellSum
    L M k F C hF hcompact hcellzero hcellMeanZero
  have hk : 1 ≤ (k : ℕ) := k.property
  have hbound := coordinateChangePeriodicCellCorrection_support_sum_bound
    R (k : ℕ) hk Ctest
    (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2)
    (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2)
    hCtest F hF hcompact hLip
  calc
    |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
        TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
          (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)| =
      |((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ C, coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ)
          (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2)
          (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) F| := by
        rw [hbridge]
    _ ≤ (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
          |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
          (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
      simpa [abs_mul, abs_of_nonneg (sq_nonneg ((k : ℝ)⁻¹))] using hbound

/-- Uniform centering over a fixed compact support and a bounded C¹ test family. The radius `R`
is chosen from `K` before the test and scale, as required by the proof of Proposition 6.6 [`prop:physical-height-transfer`] at §6.1 [`sec:quantitative-coordinate-change`].
-/
theorem st_cc_center
    (L : StationaryErgodicLozengeLaw)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 ≤ Ctest) :
    ∃ R : ℕ, ∀ M : PlaneHoneycombMatching, ∀ F : DiagonalPoint → ℝ,
      ContDiff ℝ ∞ F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      ∀ k : ℕ+,
        |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
          TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
            (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)| ≤
          (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
            |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
            (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : DiagonalPoint)
  let R : ℕ := ⌈max 0 R₀⌉₊
  have hRboundK : ∀ x ∈ K, ‖x‖ ≤ (R : ℝ) := by
    intro x hx
    have hb := hR₀ hx
    have hb' : dist x (0 : DiagonalPoint) ≤ R₀ := Metric.mem_closedBall.mp hb
    have hn : ‖x‖ ≤ max 0 R₀ := by
      have hb'' : ‖x‖ ≤ R₀ := by simpa only [dist_eq_norm, sub_zero] using hb'
      exact hb''.trans (le_max_right _ _)
    exact hn.trans (by exact_mod_cast (Nat.le_ceil (max 0 R₀)))
  refine ⟨R, ?_⟩
  intro M F hF hcompact hzero hsupport hLip k
  have hFsupport : Function.support F ⊆ K := by
    intro x hx
    by_contra hxK
    have hne : F x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne (hsupport x hxK)
  have htsupport : tsupport F ⊆ K := by
    rw [tsupport]
    exact closure_minimal hFsupport hK.isClosed
  have hRbound : ∀ x ∈ tsupport F, ‖x‖ ≤ (R : ℝ) := fun x hx =>
    hRboundK x (htsupport hx)
  exact coordinateChange_center_bound_for_test L M F hF.continuous hcompact hzero
    Ctest hCtest hLip R hRbound k

/-- Continuous-test version of the source centering bound. In particular it applies to each
fixed zero-extended Dirichlet sine mode after subtracting its mean with the common bump. -/
theorem st_cc_center_of_continuous
    (L : StationaryErgodicLozengeLaw)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 ≤ Ctest) :
    ∃ R : ℕ, ∀ M : PlaneHoneycombMatching, ∀ F : DiagonalPoint → ℝ,
      Continuous F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      ∀ k : ℕ+,
        |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
          TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
            (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)| ≤
        (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
          |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
          (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : DiagonalPoint)
  let R : ℕ := ⌈max 0 R₀⌉₊
  have hRboundK : ∀ x ∈ K, ‖x‖ ≤ (R : ℝ) := by
    intro x hx
    have hb := hR₀ hx
    have hb' : dist x (0 : DiagonalPoint) ≤ R₀ := Metric.mem_closedBall.mp hb
    have hn : ‖x‖ ≤ max 0 R₀ := by
      have hb'' : ‖x‖ ≤ R₀ := by simpa only [dist_eq_norm, sub_zero] using hb'
      exact hb''.trans (le_max_right _ _)
    exact hn.trans (by exact_mod_cast (Nat.le_ceil (max 0 R₀)))
  refine ⟨R, ?_⟩
  intro M F hF hcompact hzero hsupport hLip k
  have hFsupport : Function.support F ⊆ K := by
    intro x hx
    by_contra hxK
    have hne : F x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne (hsupport x hxK)
  have htsupport : tsupport F ⊆ K := by
    rw [tsupport]
    exact closure_minimal hFsupport hK.isClosed
  have hRbound : ∀ x ∈ tsupport F, ‖x‖ ≤ (R : ℝ) := fun x hx =>
    hRboundK x (htsupport hx)
  exact coordinateChange_center_bound_for_test L M F hF hcompact hzero
    Ctest hCtest hLip R hRbound k

/-! ### Statement — the centering estimate `st_cc_center` (§6.1 [`sec:quantitative-coordinate-change`])

`st_cc_center` states, verbatim:

```lean
theorem st_cc_center
    (L : StationaryErgodicLozengeLaw)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 ≤ Ctest) :
    ∃ R : ℕ, ∀ M : PlaneHoneycombMatching, ∀ F : DiagonalPoint → ℝ,
      ContDiff ℝ ∞ F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      ∀ k : ℕ+,
        |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ) -
          TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
            (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)| ≤
        (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
          |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
          (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ)
```

- `L` specifies the Palm centered field; the rooted matching `M` is quantified after the radius so
  that the periodic-error bound is uniform over the physical field.
- `K` and `hK` specify the fixed compact support; the final test quantifier requires smoothness,
  compact support, zero integral, support in `K`, and the common C¹ modulus `Ctest`.
- The output chooses the support radius `R` before the test and scale and gives the explicit
  `O(Ctest/k)` bound for every scale.
- The cell change of variables contributes `k⁻²`; the cover contains at most
  `((2R+3)k)²` cells; the periodic correction on each cell is at most
  `(|θ₁|+|θ₂|)Ctest/(2k)`.
- Source: §6.1 [`sec:quantitative-coordinate-change`]. The bound is deterministic;
  `coordinateChangeReferenceCoordinate_testFunctionClause` combines it with the Palm moment bound
  into convergence in probability, whereas Proposition 6.6 [`prop:physical-height-transfer`] states almost sure
  convergence.
-/

end

end TiltedIsing.Impl.Transfer

end
