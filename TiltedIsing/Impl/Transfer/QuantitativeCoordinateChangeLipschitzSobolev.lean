-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeFixedSineTests
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeSupportLipschitz
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringSource

import Mathlib.Tactic

/-! # Direct Lipschitz-to- coordinate-change passage

The Palm support estimate and the centering bridge both hold for compactly supported Lipschitz
tests. This module combines them directly and sums the fixed mode errors; no scale-dependent
smooth approximation is involved (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- Uniform physical-pairing success for compactly supported, integral-zero Lipschitz tests. -/
def coordinateChangeReferenceLipschitzSuccessEvent
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k : ℕ+) (Ctest ε : ℝ) :
    Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  {M | M ∈ physicalPalmSection →
    ∀ F : DiagonalPoint → ℝ,
      Continuous F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
          (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F (k : ℝ)| < ε}

/-- Uniform coordinate-change convergence on continuous Lipschitz tests. The only extra
probabilistic input is the exact diagonal-height second-moment helper. -/
theorem coordinateChangeReferenceCoordinate_lipschitzTestClause
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
          (coordinateChangeReferenceLipschitzSuccessEvent L K
            ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨Cloc, hCloc, hsupportMass⟩ :=
    st_cc_support_lipschitz L hvar K hK Ctest hCtest
  obtain ⟨R, hcenter⟩ := st_cc_center_of_continuous L K hK Ctest hCtest.le
  let Ccenter :=
    (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
      |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
      (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2
  have hCcenter : 0 ≤ Ccenter := by dsimp [Ccenter]; positivity
  have hscale : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let μ := L.measure.restrict physicalPalmSection
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hmass : μ.real Set.univ = lozengeOrientationDensity L 2 := by
    rw [measureReal_restrict_apply_univ,
      physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds]
  refine ⟨Cloc, hCloc, ?_⟩
  intro ε hε
  let ε₀ := ε / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hgoodLimit : Filter.Tendsto
      (fun n : ℕ => μ.real
        (coordinateChangeSupportLipschitzSuccessEvent L K ((n : ℝ) + 1)
          Ctest Cloc ε₀) / lozengeOrientationDensity L 2)
      atTop (𝓝 1) :=
    (hsupportMass ε₀ hε₀).comp hscale
  have hcenterSmall : Filter.Tendsto
      (fun n : ℕ => Ccenter / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_mul] using
      (tendsto_const_nhds.div_atTop hscale :
        Filter.Tendsto (fun n : ℕ => Ccenter / ((n : ℝ) + 1)) atTop (𝓝 0))
  have heventuallyCenter : ∀ᶠ n : ℕ in atTop,
      Ccenter / ((n : ℝ) + 1) < ε₀ :=
    hcenterSmall.eventually (Iio_mem_nhds hε₀)
  have hsubset : ∀ᶠ n : ℕ in atTop,
      coordinateChangeSupportLipschitzSuccessEvent L K ((n : ℝ) + 1)
        Ctest Cloc ε₀ ⊆
      coordinateChangeReferenceLipschitzSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε := by
    filter_upwards [heventuallyCenter] with n hn
    intro M hM
    intro hsection
    have hpair := hM hsection
    intro F hF hcompact hzero hsupport hLip
    have hscaled : ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) = (n : ℝ) + 1 := by
      norm_num
    have hcoord := hpair.2 F hF hcompact hzero hsupport hLip
    have hcent := hcenter M F hF hcompact hzero hsupport hLip
      ⟨n + 1, Nat.succ_pos n⟩
    have hcent' :
        |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
            ((n : ℝ) + 1) -
          TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
            ⟨n + 1, Nat.succ_pos n⟩
            (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)| ≤
          Ccenter / ((n : ℝ) + 1) := by
      simpa [Ccenter, hscaled, div_eq_mul_inv, mul_assoc] using hcent
    have hsum :
        |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
            ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
            (physicalPalmReferenceHeight M) -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F
            ((n : ℝ) + 1)| ≤ Ccenter / ((n : ℝ) + 1) + ε₀ := by
      calc
        _ = |(TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
                ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
                (physicalPalmReferenceHeight M) -
              coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
                ((n : ℝ) + 1)) +
            (coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1) -
              coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F
                ((n : ℝ) + 1))| := by ring_nf
        _ ≤ |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
              ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
              (physicalPalmReferenceHeight M) -
            coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1)| +
            |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1) -
            coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1)| := abs_add_le _ _
        _ ≤ Ccenter / ((n : ℝ) + 1) + ε₀ := by
          exact add_le_add (by simpa [abs_sub_comm] using hcent') hcoord
    have hlt : Ccenter / ((n : ℝ) + 1) + ε₀ < ε := by
      dsimp [ε₀] at *
      linarith
    simpa [hscaled] using lt_of_le_of_lt hsum hlt
  have hlower : ∀ᶠ n : ℕ in atTop,
      μ.real (coordinateChangeSupportLipschitzSuccessEvent L K
        ((n : ℝ) + 1) Ctest Cloc ε₀) / lozengeOrientationDensity L 2 ≤
      μ.real (coordinateChangeReferenceLipschitzSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε) / lozengeOrientationDensity L 2 := by
    filter_upwards [hsubset] with n hn
    exact div_le_div_of_nonneg_right
      (measureReal_mono hn (by finiteness)) hρ.le
  have hupper (n : ℕ) :
      μ.real (coordinateChangeReferenceLipschitzSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε) / lozengeOrientationDensity L 2 ≤ 1 := by
    have hmeasure := measureReal_mono (μ := μ)
      (Set.subset_univ (coordinateChangeReferenceLipschitzSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) (by finiteness)
    rw [hmass] at hmeasure
    exact (div_le_iff₀ hρ).2 (by simpa using hmeasure)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hgoodLimit tendsto_const_nhds
    hlower (Filter.Eventually.of_forall hupper)

/-- Energy convergence from one high-mass event for a fixed Lipschitz family. The tests may
be nonsmooth; their common Lipschitz bound is all that the direct Palm route uses. -/
theorem coordinateChangeSobolevEnergy_tendstoInProbability_of_lipschitzFamily
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (U : CorrectionRectangle)
    (s Ctest Cloc : ℝ) (hs : 2 < s) (hCtest : 0 < Ctest) (hCloc : 0 ≤ Cloc)
    (F : ℕ × ℕ → DiagonalPoint → ℝ) (scale : ℕ × ℕ → ℝ)
    (hF : ∀ j, Continuous (F j))
    (hcompact : ∀ j, HasCompactSupport (F j))
    (hzero : ∀ j, ∫ x, F j x = 0)
    (hsupport : ∀ j x, x ∉ K → F j x = 0)
    (hLip : ∀ j x y,
      |F j x - F j y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|)
    (hscale_nonneg : ∀ j, 0 ≤ scale j)
    (hscale_bound : ∀ j,
      scale j ≤ coordinateChangeRectangleSineC1Constant U *
        Real.sqrt (U.eigenvalue j))
    (Good : ℝ → ℕ → Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hGood_mass : ∀ ε, 0 < ε →
      Filter.Tendsto
        (fun n => ((L.measure.restrict physicalPalmSection).real (Good ε n)) /
          lozengeOrientationDensity L 2) atTop (𝓝 1))
    (hGood_subset : ∀ ε n, 0 < ε →
      Good ε n ⊆ physicalPalmSection ∩
        coordinateChangeReferenceLipschitzSuccessEvent L K
          ⟨n + 1, Nat.succ_pos n⟩ Ctest ε) :
    ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
          {M | ∑' j : ℕ × ℕ,
            (1 + U.eigenvalue j) ^ (-s) *
              (scale j *
                (TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
                    ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest (F j))
                    (physicalPalmReferenceHeight M) -
                  coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
                    (F j) ((n : ℝ) + 1))) ^ 2 < δ}) /
            lozengeOrientationDensity L 2) atTop (𝓝 1) := by
  intro δ hδ
  let Cspec := (coordinateChangeRectangleSineC1Constant U) ^ 2 *
    ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s)
  have hseries := coordinateChangeRectangle_eigenvalue_power_summable U s hs
  have hseries_nonneg : 0 ≤ ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := by
    apply tsum_nonneg
    intro j
    exact Real.rpow_nonneg (le_of_lt (U.eigenvalue_pos j)) _
  have hCspec : 0 ≤ Cspec := by dsimp [Cspec]; positivity
  let ε := Real.sqrt (δ / (2 * (Cspec + 1)))
  have hratio_pos : 0 < δ / (2 * (Cspec + 1)) := by positivity
  have hεpos : 0 < ε := by dsimp [ε]; exact Real.sqrt_pos.2 hratio_pos
  have hεsq : ε ^ 2 = δ / (2 * (Cspec + 1)) :=
    Real.sq_sqrt hratio_pos.le
  have henergySmall : Cspec * ε ^ 2 < δ := by
    rw [hεsq]
    have hden : 0 < 2 * (Cspec + 1) := by positivity
    have hrewrite : Cspec * (δ / (2 * (Cspec + 1))) =
        (Cspec * δ) / (2 * (Cspec + 1)) := by ring
    rw [hrewrite]
    apply (div_lt_iff₀ hden).2
    have hprod : 0 ≤ Cspec * δ := mul_nonneg hCspec hδ.le
    nlinarith [hδ, hCspec, hprod]
  letI : IsProbabilityMeasure L.measure := L.probability
  let μ := L.measure.restrict physicalPalmSection
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  let d : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching →
      ℕ × ℕ → ℝ := fun n M j =>
    scale j * (TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
        ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest (F j))
        (physicalPalmReferenceHeight M) -
      coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
        (F j) ((n : ℝ) + 1))
  have hdet : ∀ n M, M ∈ Good ε n →
      ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) * (d n M j) ^ 2 ≤
        Cspec * ε ^ 2 := by
    intro n M hM
    have ⟨hMsection, hsuccess⟩ := hGood_subset ε n hεpos hM
    have htest := hsuccess hMsection
    have hscaled : ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) =
        (n : ℝ) + 1 := by norm_num
    have herror (j : ℕ × ℕ) :
        |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
            ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest (F j))
            (physicalPalmReferenceHeight M) -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
            (F j) ((n : ℝ) + 1)| ≤ ε := by
      simpa [hscaled] using
        (le_of_lt (htest (F j) (hF j) (hcompact j) (hzero j)
          (hsupport j) (hLip j)))
    have hcoeff (j : ℕ × ℕ) :
        |d n M j| ≤ ε * coordinateChangeRectangleSineC1Constant U *
          Real.sqrt (U.eigenvalue j) := by
      change |scale j * _| ≤ _
      rw [abs_mul, abs_of_nonneg (hscale_nonneg j)]
      calc
        scale j * |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
            ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest (F j))
            (physicalPalmReferenceHeight M) -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
            (F j) ((n : ℝ) + 1)| ≤ scale j * ε :=
          mul_le_mul_of_nonneg_left (herror j) (hscale_nonneg j)
        _ ≤ (coordinateChangeRectangleSineC1Constant U *
            Real.sqrt (U.eigenvalue j)) * ε :=
          mul_le_mul_of_nonneg_right (hscale_bound j) (le_of_lt hεpos)
        _ = ε * coordinateChangeRectangleSineC1Constant U *
            Real.sqrt (U.eigenvalue j) := by ring
    have hbound := coordinateChangeRectangleSobolevError_bound U s ε hs
      (le_of_lt hεpos) (d n M) hcoeff
    dsimp [Cspec]
    calc
      _ ≤ (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
          ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := hbound
      _ = Cspec * ε ^ 2 := by dsimp [Cspec]; ring
  have hgoodSubset (n : ℕ) : Good ε n ⊆
      {M | ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) * (d n M j) ^ 2 < δ} := by
    intro M hM
    exact lt_of_le_of_lt (hdet n M hM) henergySmall
  have hmass : μ.real Set.univ = lozengeOrientationDensity L 2 := by
    rw [measureReal_restrict_apply_univ,
      physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds]
  have hlower : ∀ᶠ n : ℕ in atTop,
      μ.real (Good ε n) / lozengeOrientationDensity L 2 ≤
        μ.real {M | ∑' j : ℕ × ℕ,
          (1 + U.eigenvalue j) ^ (-s) * (d n M j) ^ 2 < δ} /
          lozengeOrientationDensity L 2 := by
    filter_upwards [] with n
    exact div_le_div_of_nonneg_right
      (measureReal_mono (hgoodSubset n) (by finiteness)) hρ.le
  have hupper (n : ℕ) :
      μ.real {M | ∑' j : ℕ × ℕ,
        (1 + U.eigenvalue j) ^ (-s) * (d n M j) ^ 2 < δ} /
        lozengeOrientationDensity L 2 ≤ 1 := by
    have hmeasure := measureReal_mono (μ := μ)
      (Set.subset_univ {M | ∑' j : ℕ × ℕ,
        (1 + U.eigenvalue j) ^ (-s) * (d n M j) ^ 2 < δ}) (by finiteness)
    rw [hmass] at hmeasure
    exact (div_le_iff₀ hρ).2 (by simpa using hmeasure)
  have hprob := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hGood_mass ε hεpos) tendsto_const_nhds hlower (Filter.Eventually.of_forall hupper)
  simpa [d, μ] using hprob

end TiltedIsing.Impl.Transfer

end
