-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationUniform
public import TiltedIsing.Impl.Transfer.WitnessFirstStepQuantitativeCutoff
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExteriorReserve
public import TiltedIsing.Impl.Transfer.WitnessMovingAllFatCharts
import TiltedIsing.Impl.Transfer.LastModeSourceFormulaF54FirstIntegration
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior

/-! # A common cap for selecting the physical first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- Select one cap before the physical first-step family. A scale below this
cap attains the quantitative selector's plateau at every compact weight
and pays both signed ultraviolet reserves and the outer fat-chart cap.
The scale used in the multiplier and in the selected cutoff is exactly the
recorded first-step scale (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_commonF54Cutoff_of_exteriorBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds A)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (c r e M : ℝ) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M) :
    ∃ p cap : ℝ, 0 < p ∧ 0 < cap ∧
      (∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
      ∀ (C₁ : FirstStepFamilyConstants), C₁.externalExponent ≤ e → C₁.externalMass ≤ M →
      C₁.scale ≤ cap →
      C₁.scale ≤ witnessMovingFatCutoffCap p r ∧
      r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128 ∧
      firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) * Real.sqrt C₁.scale ≤ p / 32 ∧
      ∀ (family : K → DressedDispersionSourceFastFamily) (s : ℝ), 0 < s →
        (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
        (∀ w, s ≤ (family w).s₀.1) →
        (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ C₁.scale) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : Ξ) T y,
          witnessFirstStepQuantitativeCutoffFamily c C₁.scale hc C₁.scale_pos β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = C₁.scale ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        WitnessMovingFirstIntegrationCompactBound A marked K family cut c := by
  obtain ⟨dFirst, hdFirst, hFirst⟩ :=
    lastMode_movingUltravioletVacuum_uniform_of_quantitativeCutoff.{0} A marked hexistence hparity K hK c hc
  obtain ⟨p, hp, hpressure, dOuter, hdOuter, hOuter, hcosts⟩ :=
    lastMode_exists_commonOuterCutoffCap_of_exteriorBounds K hK r e M hr hM
  refine ⟨p, min dFirst dOuter, hp, lt_min hdFirst hdOuter, hpressure, ?_⟩
  intro C₁ he hmass hcap
  have hfirst : C₁.scale ≤ dFirst := hcap.trans (min_le_left _ _)
  have houter : C₁.scale ≤ dOuter := hcap.trans (min_le_right _ _)
  obtain ⟨hregular, hplanar⟩ := hcosts C₁ he hmass houter
  refine ⟨houter.trans hOuter, hregular, hplanar, ?_⟩
  intro family s hs hchart hscale hsupport
  obtain ⟨cut, hselected, hgeometry, hbound, _⟩ :=
    hFirst family s C₁.scale hs C₁.scale_pos hfirst hchart hscale hsupport
  exact ⟨cut, hselected, hgeometry, hbound⟩

/-- Add the diameter-weighted exceptional torus reserve to the common
cutoff cap. The exterior parameters and the cap precede the physical
first-step record, so all three ultraviolet bounds use the same scale
and the same representative radius (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_commonF54Cutoff_withExceptionalReserve_of_exteriorBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds A)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (c r e M : ℝ) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M) :
    ∃ p cap extMass extRate : ℝ, 0 < p ∧ 0 < cap ∧ 0 < extMass ∧ 0 < extRate ∧
      (∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
        ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt d / 2 →
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
        firstIntegrationExternalWeightedL1 a
          (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
          extMass * d ^ (j : ℕ)) ∧
      (∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
      ∀ (C₁ : FirstStepFamilyConstants), C₁.externalExponent ≤ e → C₁.externalMass ≤ M →
      C₁.scale ≤ cap →
      C₁.scale ≤ witnessMovingFatCutoffCap p r ∧
      r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128 ∧
      firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) * Real.sqrt C₁.scale ≤ p / 32 ∧
      r * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32 ∧
      ∀ (family : K → DressedDispersionSourceFastFamily) (s : ℝ), 0 < s →
        (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
        (∀ w, s ≤ (family w).s₀.1) →
        (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ C₁.scale) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : Ξ) T y,
          witnessFirstStepQuantitativeCutoffFamily c C₁.scale hc C₁.scale_pos β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = C₁.scale ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        WitnessMovingFirstIntegrationCompactBound A marked K family cut c := by
  obtain ⟨p, cap, hp, hcap, hpress, hselect⟩ :=
    lastMode_commonF54Cutoff_of_exteriorBounds A marked hexistence hparity K hK c r e M hc hr hM
  obtain ⟨extMass, extRate, hExtMass, hExtRate, hExt⟩ :=
    witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
      firstParametersProfile.support
  let cost := r * Real.exp 1 * (3 * Real.exp 1 * extMass)
  let limit := p / (32 * cost)
  have hcost : 0 < cost := by dsimp [cost]; positivity
  have hlimit : 0 < limit := by dsimp [limit]; positivity
  refine ⟨p, min cap (limit ^ 2), extMass, extRate, hp, lt_min hcap (by positivity),
    hExtMass, hExtRate, fun w _ => hExt w.toLiquidHoneycombWeights, hpress, ?_⟩
  intro C₁ he hmass hscale
  obtain ⟨hcut, hreg, hplan, hbound⟩ := hselect C₁ he hmass (hscale.trans (min_le_left _ _))
  refine ⟨hcut, hreg, hplan, ?_, hbound⟩
  have hsqrt : Real.sqrt C₁.scale ≤ limit := by
    simpa only [Real.sqrt_sq hlimit.le] using
      Real.sqrt_le_sqrt (hscale.trans (min_le_right _ _))
  change cost * Real.sqrt C₁.scale ≤ p / 32
  refine (mul_le_mul_of_nonneg_left hsqrt hcost.le).trans_eq ?_
  dsimp only [limit]
  field_simp

end TiltedIsing.Impl.Transfer
