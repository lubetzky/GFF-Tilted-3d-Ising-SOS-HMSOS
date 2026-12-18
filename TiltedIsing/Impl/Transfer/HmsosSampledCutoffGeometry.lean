-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynClass
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFirstStepCutoff
import Mathlib.Tactic

/-! # Compact physical cutoff geometry before the degree and activity choices -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The support multiplier and exterior row reserves are available before
the calculus and the exterior activity. After the activity and both
analytic caps are fixed, shrinking the outer scale pays the common
pressure margin and makes the geometric and pressure clips exact at the
selected radius. The charts and cutoff use the same moving family
(Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosI103SampledCutoffGeometry_with_tuningRows_of_compactWeights
    (Liq : CoefficientRgCompactLiquidWeightSet)
    {W : Set NormalizedLiquidWeight}
    (i : W → Liq.weights) (hi : ∀ w : W, (i w).val = w.val.toLiquidHoneycombWeights)
    (sites : ℕ ≃ HexCoord) :
    ∃ extExponent extBound support extLower pressure : ℝ,
      0 < extBound ∧ 0 < support ∧ 0 < extLower ∧ 0 < pressure ∧
      (∀ w : W, pressure ≤ freeDimerPressure w.val.toLiquidHoneycombWeights) ∧
    ∀ (activity κMax : {x : ℝ // 0 < x}) {dFirst dOuter cost : ℝ},
      0 < dFirst → 0 < dOuter → 0 ≤ cost →
    ∃ u > 0, ∀ (s b : {x : ℝ // 0 < x}), s.val ≤ u → b.val ≤ u →
    ∃ (S : HmsosSampledNormalizationFirstStep W dOuter extExponent extBound)
      (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
        AdaptedInfraredCutoffData),
      S.s = s ∧ S.b = b ∧ S.sites = sites ∧ S.κMax = κMax ∧
      S.constants.scale ≤ dFirst ∧ S.constants.scale = support * S.s.val ∧
      S.constants.externalExponent = extLower * Real.sqrt S.s.val ∧
      firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * activity.val) *
        Real.sqrt S.constants.scale ≤ pressure / 32 ∧
      (∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y)) ∧
      (∀ w : W, S.constants.scale = firstStepFamilyMovingSupportConstant (S.exactZero w).source *
        (S.exactZero w).s₀.val) ∧
      (∀ w : W, S.constants.scale ≤ firstIntegrationBoundaryScale w.val.toLiquidHoneycombWeights / 4 ∧
        S.constants.scale ≤ ‖liquidRootPlus w.val.toLiquidHoneycombWeights -
          liquidRootMinus w.val.toLiquidHoneycombWeights‖ / 12) ∧
      (∃ row : (ℤ × ℤ) → ℝ, (∀ x, 0 ≤ row x) ∧
        Summable (fun x => firstIntegrationSpatialWeight S.constants.externalExponent x * row x) ∧
        ∀ w y x, ‖(S.family w).externalKernel y x‖ ≤ row x) ∧
      ∀ (w : W) (e : ℝ), 0 ≤ e → e ≤ cost →
        min (torusFirstStepSourceCutoffRadius w.val.toLiquidHoneycombWeights)
          (min S.constants.scale ((freeDimerPressure w.val.toLiquidHoneycombWeights /
            (32 * (e + 1))) ^ 2)) = (S.cut w).cutoff.d.val := by
  obtain ⟨extExponent, extBound, support, extLower, hExtBound, hSupport, hExtLower, prepare⟩ :=
    coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes_of_cap
      Liq (c := 0) le_rfl
  obtain ⟨pressure, hPressure, hPressureLiq⟩ := freeDimerPressure_uniform_lowerBound Liq
  refine ⟨extExponent, extBound, support, extLower, pressure, hExtBound, hSupport, hExtLower,
    hPressure, fun w => hi w ▸ hPressureLiq (i w).val (i w).property, ?_⟩
  intro activity κMax dFirst dOuter cost hFirst hOuter hCost
  obtain ⟨cap, hCap, clips⟩ := coefficientRgF54Cutoff_exactRadius_of_commonCaps Liq hFirst hOuter hCost
  let exteriorCost := (2 * Real.exp 1 * activity.val) * (3 * Real.exp extExponent * extBound)
  have hExteriorCost : 0 < exteriorCost := by
    dsimp [exteriorCost]
    positivity [activity.property]
  let reserve := (pressure / (32 * exteriorCost)) ^ 2
  have hReserve : 0 < reserve := by dsimp [reserve]; positivity
  obtain ⟨u, hu, select⟩ := prepare (min (min dFirst dOuter) (min cap reserve))
    (lt_min (lt_min hFirst hOuter) (lt_min hCap hReserve))
  refine ⟨min u 1, lt_min hu one_pos, fun s b hs hb => ?_⟩
  obtain ⟨C, K, _, _, _, hC, hScale, hExt, hMass, hExtScale, _, _, ⟨row, hRow₀, hRow, hExtRow⟩, hFamily⟩ :=
    select s (hs.trans (min_le_left _ _)) b.val b.property (hb.trans (min_le_left _ _))
  choose Wt hsf hbf hsz hbz hSmall hSupportEq hWeight hCov hExterior _hFat hBoundary hSep using hFamily
  have hCcaps := hC.trans (min_le_left _ _)
  have hCres := hC.trans (min_le_right _ _)
  have hClip (w : W) := clips (i w).val (i w).property C (hCres.trans (min_le_left _ _))
  have hCut (w : W) := coefficientRgTorusFirstStepCutoff_exists_of_scale_le (i w).val C (hClip w).2.2.1
  choose cut hCutWeight hCutProfile hCutScale using hCut
  let E (w : W) : DressedDispersionSourceExactZeroFamily :=
    ⟨kasteleynDressedDispersionSourceWith (i w).val (Wt (i w)), s, b.val, b.property,
      hsz (i w), hbz (i w)⟩
  let S : HmsosSampledNormalizationFirstStep W dOuter extExponent extBound :=
    { s := s
      b := b
      exactZero := E
      s_eq := fun _ => rfl
      b_eq := fun _ => rfl
      chart_eq := fun w => congrArg kasteleynFamilyChart (hi w)
      s_le_one := hs.trans (min_le_right _ _)
      constants := C
      scale_le := hCcaps.trans (min_le_right _ _)
      externalExponent_le := hExt
      externalMass_le := hMass
      support_le := fun w => (hSupportEq (i w)).symm.le
      cut := cut
      cut_eq := fun w => ⟨(hCutWeight w).trans (hi w), hCutProfile w, hCutScale w⟩
      family := fun w => K (i w)
      weights_eq := fun w => (hWeight (i w)).trans (hi w)
      covariance_eq := fun w => hCov (i w)
      exterior_eq := fun w y k => (hi w) ▸ hExterior (i w) y k
      sites := sites
      κMax := κMax }
  choose D hD using fun w => coefficientRgMovingOuterCutoffs_s2PhysicalChart_of_scale (E w) (hSmall (i w))
  have hCostLe : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * activity.val) ≤ exteriorCost :=
    firstStepFamilyExternalCostConstant_le C (by positivity [activity.property]) hExt hMass
  have hRoot : Real.sqrt C.scale ≤ pressure / (32 * exteriorCost) := by
    have h := Real.sqrt_le_sqrt (hCres.trans (min_le_right cap reserve))
    rwa [show reserve = (pressure / (32 * exteriorCost)) ^ 2 from rfl,
      Real.sqrt_sq (by positivity)] at h
  refine ⟨S, D, rfl, rfl, rfl, rfl, ?_, hScale, hExtScale, ?_, hD,
    fun w => hSupportEq (i w), fun w => ?_, ⟨row, hRow₀, hRow, fun w => hExtRow (i w)⟩, ?_⟩
  · exact hCcaps.trans (min_le_left _ _)
  · change firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * activity.val) *
      Real.sqrt C.scale ≤ pressure / 32
    calc
      _ ≤ exteriorCost * Real.sqrt C.scale := mul_le_mul_of_nonneg_right hCostLe (Real.sqrt_nonneg _)
      _ ≤ exteriorCost * (pressure / (32 * exteriorCost)) :=
        mul_le_mul_of_nonneg_left hRoot hExteriorCost.le
      _ = pressure / 32 := by field_simp
  · rw [← hi w]
    exact ⟨hBoundary (i w), hSep (i w)⟩
  · intro w e he heCost
    change min (torusFirstStepSourceCutoffRadius w.val.toLiquidHoneycombWeights)
      (min C.scale ((freeDimerPressure w.val.toLiquidHoneycombWeights / (32 * (e + 1))) ^ 2)) =
      (cut w).cutoff.d.val
    rw [← hi w, hCutScale w]
    exact (hClip w).2.2.2 e he heCost

/-- The frame uses the scale, pressure margin and exact clips of the
selected first step. The constructor with tuning rows retains the
additional coefficientwise continuity data for the same choice. -/
theorem hmsosI103SampledCutoffGeometry_of_compactWeights
    (Liq : CoefficientRgCompactLiquidWeightSet)
    {W : Set NormalizedLiquidWeight}
    (i : W → Liq.weights) (hi : ∀ w : W, (i w).val = w.val.toLiquidHoneycombWeights)
    (sites : ℕ ≃ HexCoord) :
    ∃ extExponent extBound support extLower pressure : ℝ,
      0 < extBound ∧ 0 < support ∧ 0 < extLower ∧ 0 < pressure ∧
      (∀ w : W, pressure ≤ freeDimerPressure w.val.toLiquidHoneycombWeights) ∧
    ∀ (activity κMax : {x : ℝ // 0 < x}) {dFirst dOuter cost : ℝ},
      0 < dFirst → 0 < dOuter → 0 ≤ cost →
    ∃ u > 0, ∀ (s b : {x : ℝ // 0 < x}), s.val ≤ u → b.val ≤ u →
    ∃ (S : HmsosSampledNormalizationFirstStep W dOuter extExponent extBound)
      (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
        AdaptedInfraredCutoffData),
      S.s = s ∧ S.b = b ∧ S.sites = sites ∧ S.κMax = κMax ∧
      S.constants.scale ≤ dFirst ∧ S.constants.scale = support * S.s.val ∧
      S.constants.externalExponent = extLower * Real.sqrt S.s.val ∧
      firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * activity.val) *
        Real.sqrt S.constants.scale ≤ pressure / 32 ∧
      (∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y)) ∧
      ∀ (w : W) (e : ℝ), 0 ≤ e → e ≤ cost →
        min (torusFirstStepSourceCutoffRadius w.val.toLiquidHoneycombWeights)
          (min S.constants.scale ((freeDimerPressure w.val.toLiquidHoneycombWeights /
            (32 * (e + 1))) ^ 2)) = (S.cut w).cutoff.d.val := by
  obtain ⟨extExponent, extBound, support, extLower, pressure, hExtBound, hSupport, hExtLower,
    hPressure, hPressureW, geometry⟩ :=
    hmsosI103SampledCutoffGeometry_with_tuningRows_of_compactWeights Liq i hi sites
  refine ⟨extExponent, extBound, support, extLower, pressure, hExtBound, hSupport, hExtLower,
    hPressure, hPressureW, ?_⟩
  intro activity κMax dFirst dOuter cost hFirst hOuter hCost
  obtain ⟨u, hu, select⟩ := geometry activity κMax hFirst hOuter hCost
  refine ⟨u, hu, fun s b hs hb => ?_⟩
  obtain ⟨S, D, hs', hb', hSites, hκ, hFirst', hScale, hExt, hPressure', hD, _, _, _, hClip⟩ :=
    select s b hs hb
  exact ⟨S, D, hs', hb', hSites, hκ, hFirst', hScale, hExt, hPressure', hD, hClip⟩

end TiltedIsing.Impl.Transfer
