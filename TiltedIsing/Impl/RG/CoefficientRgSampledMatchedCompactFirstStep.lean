-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCompactPhysicalFirstReadouts
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFirstStepCutoff

/-! # Compact physical first-step jets at the exact selector scale -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge
open scoped ENNReal

/-- The physical moving first-step record, its cutoff and the initial
readout estimates use the same scale and exterior multiplier. Both the
analytic and outer upper guards hold for that record, and neither geometric
nor pressure clipping changes the selected scale for costs in the common
bound. All cutoff choices precede temperature and the chart point
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgCompactPhysicalFirstReadouts_with_f54Cutoffs_of_externalInputs
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (W : CoefficientRgCompactLiquidWeightSet)
    (ε : ConditionalRGDegreeParameter) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ extExponent extBound support extLower : ℝ, 0 < extBound ∧ 0 < support ∧ 0 < extLower ∧
    ∀ {dFirst dOuter E : ℝ}, 0 < dFirst → 0 < dOuter → 0 ≤ E →
    ∃ u : ℝ, 0 < u ∧ ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b),
      s.val ≤ u → b ≤ u →
      ∃ (C : FirstStepFamilyConstants)
        (K : W.weights → FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (D : W.weights → DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
        (cut : W.weights → TorusFirstStepCutoff)
        (a κ : {x : ℝ // 0 < x}) (Cd cd : ℝ),
        C.scale ≤ dFirst ∧ C.scale ≤ dOuter ∧ C.scale = support * s.val ∧
        C.externalExponent ≤ extExponent ∧ C.externalMass ≤ extBound ∧
        C.externalExponent = extLower * Real.sqrt s.val ∧ 0 < Cd ∧ 0 < cd ∧
        (∀ i : W.weights,
          (cut i).cutoff.weights = i.val ∧ (cut i).profile = firstParametersProfile ∧
          (cut i).cutoff.d.val = C.scale ∧
          (∀ y k, (K i).externalMultiplier y k =
            firstStepFamilyPeriodicExternal (cut i).cutoff.weights (cut i).profile.toFun
              (2 * (cut i).cutoff.d.val) k) ∧
          ∀ cost : ℝ, 0 ≤ cost → cost ≤ E →
            min (torusFirstStepSourceCutoffRadius i.val)
              (min C.scale ((freeDimerPressure i.val / (32 * (cost + 1))) ^ 2)) =
              (cut i).cutoff.d.val) ∧
        (∀ i : W.weights,
          ∃ (Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val))
            (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt))
            (hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt)),
          let fast := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
          s.val ≤ dressedDispersionFamilyExactZeroScale fast.source ∧
          b ≤ dressedDispersionFamilyExactZeroScale fast.source ∧
          C.scale = firstStepFamilyMovingSupportConstant fast.source * s.val ∧
          (K i).weights = i.val ∧
          (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement fast y x) ∧
          (∀ y k, (K i).externalMultiplier y k =
            firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
          firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * (4 / ε.val)) *
            Real.sqrt C.scale ≤ freeDimerPressure i.val / 32 ∧
          ∀ y, S2PhysicalChart fast y (D i y)) ∧
        ∀ᶠ β : ℝ in atTop,
          ∀ (hβ : β ∈ (family.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (family.slice β).parameterRange)
            (Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ)
            (i : W.weights) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
          let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
          let d := coefficientRgMovingScale Cd cd β
          ∃ hp : ∀ y ω ω', ω ≠ ω' → 2 * s.val < momentumTorusDistance ((D i y).shell.p ω) ((D i y).shell.p ω'),
          ∃ hK : ∀ y, anchoredKernelNorm (movingFirstStepSignedKernel Q (K i) L T 1 sites y) a c ≠ ⊤,
            let V y := movingFirstStepPhysicalInteraction Q L T (K i) y sites a c s
              (D i y).shell.p (hp y) (hK y)
            let U y := (V y).toJetKernel
            let σ y := (U y).symbol 1 (jetQuadraticLabels 0) 0
            let g y := (((U y).localReadout s.val).slope 0 0, ((U y).localReadout s.val).slope 0 1)
            (∀ y, CoefficientRgMovingEndpointBoundsAt (V y) ε s κ ρ d) ∧
            Continuous σ ∧ Continuous g ∧
            (∀ y, s.val⁻¹ * ‖σ y‖ + ‖g y‖ ≤ d) ∧
            (∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (s.val / 2))) ∧
            Continuous (fun y => ((U y).localReadout (s.val / 2)).quartic.re) ∧
            (∀ y, (U y).PhysicalReal) ∧
            (∀ y, |((U y).localReadout (s.val / 2)).quartic.re| ≤ d) := by
  obtain ⟨extExponent, extBound, support, extLower, hExtBound, hSupport, hExtLower, hcapData⟩ :=
    coefficientRgCompactPhysicalFirstReadouts_of_externalInputs_and_cap
      family W ε hρ hρε hexistence hparity
  refine ⟨extExponent, extBound, support, extLower, hExtBound, hSupport, hExtLower, ?_⟩
  intro dFirst dOuter E hFirst hOuter hE
  obtain ⟨d, hd, hcapped⟩ :=
    coefficientRgF54Cutoff_exactRadius_of_commonCaps W hFirst hOuter hE
  let cap := min (min dFirst dOuter) d
  have hcap : 0 < cap := lt_min (lt_min hFirst hOuter) hd
  obtain ⟨u, hu, hreadouts⟩ := hcapData cap hcap
  refine ⟨u, hu, fun s b hb hs hbs => ?_⟩
  obtain ⟨C, K, D, a, κ, Cd, cd, hC, hCScale, hExtExponent, hExtMass, hExtScale,
    hCd, hcd, hphysical, hreadouts⟩ :=
    hreadouts s b hb hs hbs
  have hCfirst : C.scale ≤ dFirst := hC.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCouter : C.scale ≤ dOuter := hC.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcut (i : W.weights) := coefficientRgTorusFirstStepCutoff_exists_of_scale_le i.val C
    (hcapped i.val i.property C (hC.trans (min_le_right _ _))).2.2.1
  choose cut hw hprofile hscale using hcut
  refine ⟨C, K, D, cut, a, κ, Cd, cd, hCfirst, hCouter, hCScale, hExtExponent, hExtMass,
    hExtScale, hCd, hcd, ?_, hphysical, hreadouts⟩
  intro i
  obtain ⟨_, _, _, _, _, _, _, _, hext, _, _⟩ := hphysical i
  refine ⟨hw i, hprofile i, hscale i, fun y k => ?_, fun cost hz hcost => ?_⟩
  · rw [hw i, hprofile i, hscale i, hext]
  · rw [hscale i]
    exact (hcapped i.val i.property C (hC.trans (min_le_right _ _))).2.2.2 cost hz hcost

end TiltedIsing.Impl.RG
