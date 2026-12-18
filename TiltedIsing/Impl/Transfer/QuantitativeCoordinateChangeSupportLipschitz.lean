-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeSupportNode
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode

import Mathlib.Tactic

/-! # Shared localization for compactly supported Lipschitz tests

The chart estimate in `eq:coordinate-error-second-moment` depends on continuity, compact support,
and the Lipschitz constant. This variant of the proof of Proposition 6.6 [`prop:physical-height-transfer`] exposes that estimate to the fixed
zero-extended sine modes used by the Palm and Sobolev arguments, without smoothing tests
depending on the scale (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge

private theorem coordinateChangePalmSection_lipschitzEnergyTail_tendsto_zero
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (Cloc Ctest ε : ℝ) (hCloc : 0 ≤ Cloc) (hCtest : 0 < Ctest) (hε : 0 < ε) :
    Filter.Tendsto
      (fun k : ℝ => (L.measure.restrict physicalPalmSection).real
        {M | ε ≤ (Ctest / k ^ 3) *
          coordinateChangeLocalizedHeightEnergy L (Cloc * k) M})
      atTop (𝓝 0) := by
  have hroot := coordinateChangeLocalizedHeightEnergy_scaled_probability_tendsto_zero
    L hvar Ctest Cloc ε hCtest hCloc hε
  have hsection : L.measure.restrict physicalPalmSection =
      L.measure.restrict coordinateChangePalmRootEvent :=
    Measure.restrict_congr_set
      (physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds)
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hnormalized : Filter.Tendsto
      (fun k : ℝ => ((L.measure.restrict physicalPalmSection).real
        {M | ε ≤ (Ctest / k ^ 3) *
          coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
          lozengeOrientationDensity L 2) atTop (𝓝 0) := by
    simpa [hsection] using hroot
  have hmul := hnormalized.mul (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℝ => lozengeOrientationDensity L 2) atTop
      (𝓝 (lozengeOrientationDensity L 2)))
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hρ.ne'] using hmul

/-- The shared localization event together with the simultaneous chart-error bound for all
continuous, compactly supported, zero-mean tests in a fixed Lipschitz family. -/
def coordinateChangeSupportLipschitzSuccessEvent
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k Ctest Cloc ε : ℝ) : Set PlaneHoneycombMatching :=
  {M | M ∈ physicalPalmSection →
    coordinateChangeSharedLocalizationEvent L M K k (Cloc * k) ∧
    ∀ F : DiagonalPoint → ℝ,
      Continuous F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤ ε}

/-- Lipschitz-test strengthening of the proof of Proposition 6.6 [`prop:physical-height-transfer`]. Its event uses one radius for the whole
family, and its normalized probability tends to one under horizontal-face Palm conditioning.
The only additional premise is `HmsosDiagonalHeightSecondMoment`, an expanded form of the moment
hypothesis of Proposition 6.6 [`prop:physical-height-transfer`]. -/
theorem st_cc_support_lipschitz
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun k : ℝ => ((L.measure.restrict physicalPalmSection).real
          (coordinateChangeSupportLipschitzSuccessEvent L K k Ctest Cloc ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨Cloc, hCloc, hlocal⟩ :=
    coordinateChangeSharedLocalizationEvent_restrictedMeasure_tendsto_mass L K hK
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  let μ := L.measure.restrict physicalPalmSection
  have hmass : μ.real Set.univ = lozengeOrientationDensity L 2 := by
    rw [measureReal_restrict_apply_univ,
      physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds]
  have hlocalReal : Filter.Tendsto
      (fun k : ℝ => μ.real
        {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)})
      atTop (𝓝 (lozengeOrientationDensity L 2)) := by
    have hcont := (ENNReal.continuousAt_toReal
      (measure_ne_top μ Set.univ)).tendsto
    have hcomp := hcont.comp hlocal
    have hlim : (μ Set.univ).toReal = lozengeOrientationDensity L 2 := by
      simpa [Measure.real] using hmass
    rw [hlim] at hcomp
    change Filter.Tendsto
      (fun k : ℝ => ENNReal.toReal
        (μ {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)}))
      atTop (𝓝 (lozengeOrientationDensity L 2))
    exact hcomp
  refine ⟨Cloc, hCloc, ?_⟩
  intro ε hε
  have hbad := coordinateChangePalmSection_lipschitzEnergyTail_tendsto_zero
    L hvar Cloc Ctest ε hCloc hCtest hε
  let A : ℝ → Set PlaneHoneycombMatching := fun k =>
    {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)}
  let B : ℝ → Set PlaneHoneycombMatching := fun k =>
    {M | ε ≤ (Ctest / k ^ 3) * coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}
  let G : ℝ → Set PlaneHoneycombMatching := fun k => A k ∩ (B k)ᶜ
  have hlower (k : ℝ) : μ.real (A k) - μ.real (B k) ≤ μ.real (G k) := by
    have hcover : A k ⊆ G k ∪ B k := by
      intro M hM
      by_cases hbadM : M ∈ B k
      · exact Or.inr hbadM
      · exact Or.inl ⟨hM, hbadM⟩
    have hmeasure := (measureReal_mono hcover (by finiteness)).trans
      (measureReal_union_le (μ := μ) _ _)
    dsimp [G] at hmeasure
    linarith
  have hupper (k : ℝ) : μ.real (G k) ≤ lozengeOrientationDensity L 2 := by
    calc
      μ.real (G k) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _) (by finiteness)
      _ = lozengeOrientationDensity L 2 := hmass
  have hlowTendsto : Filter.Tendsto
      (fun k : ℝ => μ.real (A k) - μ.real (B k)) atTop
      (𝓝 (lozengeOrientationDensity L 2)) := by
    simpa [sub_zero] using hlocalReal.sub hbad
  have hgood : Filter.Tendsto (fun k : ℝ => μ.real (G k)) atTop
      (𝓝 (lozengeOrientationDensity L 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowTendsto tendsto_const_nhds
      (Filter.Eventually.of_forall hlower) (Filter.Eventually.of_forall hupper)
  have hgoodSubset (k : ℝ) (hk : 0 < k) :
      G k ⊆ coordinateChangeSupportLipschitzSuccessEvent L K k Ctest Cloc ε := by
    intro M hM
    rcases hM with ⟨hshared, hnotbad⟩
    intro hsection
    refine ⟨hshared, ?_⟩
    intro F hF hcompact hzero hsupport hLip
    have hE := coordinateChangeSharedLocalizationEvent_implies_testEvent
      L M K k (Cloc * k) F hsupport hshared
    have herr := eq_coordinate_error_second_moment_of_continuous
      L M hsection F k Ctest Cloc hF hcompact hzero hk hCtest.le hCloc hLip hE
    have hsmall : (Ctest / k ^ 3) *
        coordinateChangeLocalizedHeightEnergy L (Cloc * k) M < ε :=
      lt_of_not_ge hnotbad
    exact herr.trans (le_of_lt (by simpa [coordinateChangeLocalizedHeightEnergy] using hsmall))
  have hsuccessLower : ∀ᶠ k : ℝ in atTop,
      μ.real (G k) ≤ μ.real
        (coordinateChangeSupportLipschitzSuccessEvent L K k Ctest Cloc ε) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
    exact measureReal_mono (hgoodSubset k (by linarith)) (by finiteness)
  have hsuccessUpper (k : ℝ) : μ.real
      (coordinateChangeSupportLipschitzSuccessEvent L K k Ctest Cloc ε) ≤
        lozengeOrientationDensity L 2 := by
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _) (by finiteness)
      _ = lozengeOrientationDensity L 2 := hmass
  have hsuccess : Filter.Tendsto
      (fun k : ℝ => μ.real
        (coordinateChangeSupportLipschitzSuccessEvent L K k Ctest Cloc ε))
      atTop (𝓝 (lozengeOrientationDensity L 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds
      hsuccessLower (Filter.Eventually.of_forall hsuccessUpper)
  simpa [hρ.ne', one_mul] using hsuccess.div_const (lozengeOrientationDensity L 2)

end TiltedIsing.Impl.Transfer

end
