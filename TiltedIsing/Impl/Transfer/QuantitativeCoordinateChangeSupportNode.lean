-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmMoment
import Mathlib.Tactic

/-!
# Uniform coordinate-error control in the proof of Proposition 6.6 [`prop:physical-height-transfer`]

The shared compact-support localization event and the Palm second-moment/Markov bound are
assembled here into uniform convergence in probability, under `HmsosDiagonalHeightSecondMoment`, an
expanded form of the moment hypothesis of Proposition 6.6 (§6.1 [`sec:quantitative-coordinate-change`]). Proposition 6.6
states almost sure convergence.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped ContDiff

/-- Real-measure form of the Palm energy tail, transferred from the orientation event to the
canonical proper-lift Palm section. -/
private theorem coordinateChangePalmSection_energyTail_tendsto_zero
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (Cloc Ctest ε : ℝ) (hCloc : 0 ≤ Cloc) (hCtest : 0 < Ctest) (hε : 0 < ε) :
    Filter.Tendsto
      (fun k : ℝ =>
        ((L.measure.restrict physicalPalmSection).real
          {M | ε ≤ (Ctest / k ^ 3) *
            coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
          lozengeOrientationDensity L 2)
      atTop (𝓝 0) := by
  have hroot := coordinateChangeLocalizedHeightEnergy_scaled_probability_tendsto_zero
    L hvar Ctest Cloc ε hCtest hCloc hε
  have hsection : L.measure.restrict physicalPalmSection =
      L.measure.restrict coordinateChangePalmRootEvent :=
    Measure.restrict_congr_set
      (physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds)
  simpa [hsection] using hroot

private theorem coordinateChangePalmSection_energyTail_measureReal_tendsto_zero
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (Cloc Ctest ε : ℝ) (hCloc : 0 ≤ Cloc) (hCtest : 0 < Ctest) (hε : 0 < ε) :
    Filter.Tendsto
      (fun k : ℝ =>
        (L.measure.restrict physicalPalmSection).real
          {M | ε ≤ (Ctest / k ^ 3) *
            coordinateChangeLocalizedHeightEnergy L (Cloc * k) M})
      atTop (𝓝 0) := by
  have htail := coordinateChangePalmSection_energyTail_tendsto_zero
    L hvar Cloc Ctest ε hCloc hCtest hε
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hmul := htail.mul (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℝ => lozengeOrientationDensity L 2) atTop
      (𝓝 (lozengeOrientationDensity L 2)))
  simpa [div_eq_mul_inv, mul_assoc, hρ.ne'] using hmul

/-- The test-family event on which every supported zero-mean test with the fixed C¹ bound has
coordinate error at most `ε`. -/
def coordinateChangeSupportSuccessEvent
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k Ctest Cloc ε : ℝ) : Set PlaneHoneycombMatching :=
  {M | M ∈ physicalPalmSection →
    coordinateChangeSharedLocalizationEvent L M K k (Cloc * k) ∧
    ∀ F : DiagonalPoint → ℝ,
      ContDiff ℝ ∞ F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤ ε}

/-- The proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. For each compact support and
fixed bounded C¹ test family, one shared localization radius works for every test. The event of
simultaneous coordinate-error control has conditional Palm probability tending to one. Besides
the law `L` and the test family, its only hypothesis is `HmsosDiagonalHeightSecondMoment`, an
expanded form of the moment hypothesis of Proposition 6.6 (see its docstring). -/
theorem st_cc_support
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun k : ℝ =>
          ((L.measure.restrict physicalPalmSection).real
            (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨Cloc, hCloc, hlocal⟩ :=
    coordinateChangeSharedLocalizationEvent_restrictedMeasure_tendsto_mass L K hK
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hmass : (L.measure.restrict physicalPalmSection).real Set.univ =
      lozengeOrientationDensity L 2 := by
    rw [measureReal_restrict_apply_univ,
      physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds]
  refine ⟨Cloc, hCloc, ?_⟩
  intro ε hε
  have hlocalReal : Filter.Tendsto
      (fun k : ℝ => (L.measure.restrict physicalPalmSection).real
        {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)})
      atTop (𝓝 (lozengeOrientationDensity L 2)) := by
    have hcont := (ENNReal.continuousAt_toReal
      (measure_ne_top (L.measure.restrict physicalPalmSection) Set.univ)).tendsto
    have hcomp := hcont.comp hlocal
    have hlim : ((L.measure.restrict physicalPalmSection) Set.univ).toReal =
        lozengeOrientationDensity L 2 := by
      simpa [Measure.real] using hmass
    rw [hlim] at hcomp
    change Filter.Tendsto
      (fun k : ℝ => ENNReal.toReal
        ((L.measure.restrict physicalPalmSection)
          {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)}))
      atTop (𝓝 (lozengeOrientationDensity L 2))
    exact hcomp
  have hbad := coordinateChangePalmSection_energyTail_measureReal_tendsto_zero
    L hvar Cloc Ctest ε hCloc hCtest hε
  let μ := L.measure.restrict physicalPalmSection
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
  have hgoodSubsetSuccess (k : ℝ) (hk : 0 < k) :
      G k ⊆ coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε := by
    intro M hMgood hM
    rcases hMgood with ⟨hshared, hnotbad⟩
    refine ⟨hshared, ?_⟩
    intro F hF hcompact hzero hsupport hLip
    have hE := coordinateChangeSharedLocalizationEvent_implies_testEvent
      L M K k (Cloc * k) F hsupport hshared
    have hdet := eq_coordinate_error_second_moment
      L M hM F k Ctest Cloc hF hcompact hzero hk (le_of_lt hCtest) hCloc hLip hE
    have hdet' : |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤
        (Ctest / k ^ 3) * coordinateChangeLocalizedHeightEnergy L (Cloc * k) M := by
      simpa [coordinateChangeLocalizedHeightEnergy] using hdet
    have hsmall : (Ctest / k ^ 3) *
        coordinateChangeLocalizedHeightEnergy L (Cloc * k) M < ε :=
      lt_of_not_ge hnotbad
    exact hdet'.trans hsmall.le
  have hsuccessLower : ∀ᶠ k : ℝ in atTop,
      μ.real (G k) ≤ μ.real
        (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
    exact measureReal_mono (hgoodSubsetSuccess k (by linarith))
  have hsuccessUpper (k : ℝ) :
      μ.real (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε) ≤
        lozengeOrientationDensity L 2 := by
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _) (by finiteness)
      _ = lozengeOrientationDensity L 2 := hmass
  have hsuccess : Filter.Tendsto
      (fun k : ℝ => μ.real
        (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε))
      atTop (𝓝 (lozengeOrientationDensity L 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds
      hsuccessLower (Filter.Eventually.of_forall hsuccessUpper)
  simpa [hρ.ne', one_mul] using
    hsuccess.div_const (lozengeOrientationDensity L 2)

/-! ### Statement — the proof of Proposition 6.6 [`prop:physical-height-transfer`]

The node declaration `st_cc_support` states, verbatim:

```lean
theorem st_cc_support
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun k : ℝ =>
          ((L.measure.restrict physicalPalmSection).real
            (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1)
```

- Source physical Palm coupling: `L`; the canonical horizontal-face Palm section is
  `physicalPalmSection`, and its mass is the orientation-2 density.
- Moment hypothesis: `hvar : HmsosDiagonalHeightSecondMoment L`, an expanded form of the moment
  hypothesis of Proposition 6.6 [`prop:physical-height-transfer`] (see its docstring).
- Fixed compact support and uniform C¹ family: `K`, `hK`, `Ctest`, and `hCtest`.
- Uniform quantifier over tests: every `F` in `coordinateChangeSupportSuccessEvent` has smoothness,
  compact support, zero integral, support in `K`, and the fixed C¹ Lipschitz bound.
- The one shared localization radius `Cloc` is chosen before the error threshold and scale limit;
  for each `ε>0`, the normalized conditional Palm probability of simultaneous error at most `ε`
  tends to one.
- The deterministic implication is `eq_coordinate_error_second_moment_of_sharedLocalization`;
  the random energy tail is `coordinateChangeLocalizedHeightEnergy_scaled_probability_tendsto_zero`.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
