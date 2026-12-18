-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCompactFirstStep
public import TiltedIsing.Impl.Transfer.HmsosSampledUniformShellBudget
import Mathlib.Tactic

/-! # The common first step in the HMSOS normalization carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The physical readouts and the HMSOS normalization record use the same
compact cutoff, signed first-step constants, fast covariance and family.
The exterior ceilings precede the two analytic caps, and the chart and
temperature bounds remain those of the original constructor
(Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosI103SampledFirstStep_of_compactCutoffs
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (Liq : CoefficientRgCompactLiquidWeightSet)
    {W : Set NormalizedLiquidWeight} (i : W → Liq.weights)
    (hi : ∀ w : W, (i w).val = w.val.toLiquidHoneycombWeights)
    (ε : ConditionalRGDegreeParameter) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (sites : ℕ ≃ HexCoord) :
    ∃ extExponent extBound support extLower : ℝ, 0 < extBound ∧ 0 < support ∧ 0 < extLower ∧
    ∀ {dFirst dOuter cost : ℝ}, 0 < dFirst → 0 < dOuter → 0 ≤ cost →
    ∃ u > 0, ∀ (s b : {x : ℝ // 0 < x}), s.val ≤ u → b.val ≤ u →
    ∃ (S : HmsosSampledNormalizationFirstStep W dOuter extExponent extBound)
      (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
        AdaptedInfraredCutoffData)
      (a : {x : ℝ // 0 < x}) (Cd cd : ℝ),
      S.s = s ∧ S.b = b ∧ S.sites = sites ∧ S.constants.scale ≤ dFirst ∧
      S.constants.scale = support * s.val ∧
      S.constants.externalExponent = extLower * Real.sqrt s.val ∧
      0 < Cd ∧ 0 < cd ∧
      (∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y)) ∧
      (∀ w : W, S.constants.scale = firstStepFamilyMovingSupportConstant (S.exactZero w).source *
        (S.exactZero w).s₀.val) ∧
      (∀ w : W, firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * (4 / ε.val)) *
        Real.sqrt S.constants.scale ≤ freeDimerPressure w.val.toLiquidHoneycombWeights / 32) ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (w : W) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
      let d := coefficientRgMovingScale Cd cd β
      ∃ hp : ∀ y ν ν', ν ≠ ν' →
        2 * S.s.val < momentumTorusDistance ((D w y).shell.p ν) ((D w y).shell.p ν'),
      ∃ hK : ∀ y, anchoredKernelNorm (movingFirstStepSignedKernel Q (S.family w)
          L T 1 S.sites y) a c ≠ ⊤,
        let V y := movingFirstStepPhysicalInteraction Q L T (S.family w) y S.sites a c S.s
          (D w y).shell.p (hp y) (hK y)
        let U y := (V y).toJetKernel
        let σ y := (U y).symbol 1 (jetQuadraticLabels 0) 0
        let g y := (((U y).localReadout S.s.val).slope 0 0, ((U y).localReadout S.s.val).slope 0 1)
        (∀ y, CoefficientRgMovingEndpointBoundsAt (V y) ε S.s S.κMax ρ d) ∧
        Continuous σ ∧ Continuous g ∧
        (∀ y, S.s.val⁻¹ * ‖σ y‖ + ‖g y‖ ≤ d) ∧
        (∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (S.s.val / 2))) ∧
        Continuous (fun y => ((U y).localReadout (S.s.val / 2)).quartic.re) ∧
        (∀ y, (U y).PhysicalReal) ∧
        (∀ y, |((U y).localReadout (S.s.val / 2)).quartic.re| ≤ d) := by
  obtain ⟨extExponent, extBound, support, extLower, hExtBound, hSupportBound, hExtLower, firstStep⟩ :=
    coefficientRgCompactPhysicalFirstReadouts_with_f54Cutoffs_of_externalInputs
      F Liq ε hρ hρε hexistence hparity
  refine ⟨extExponent, extBound, support, extLower, hExtBound, hSupportBound, hExtLower, ?_⟩
  intro dFirst dOuter cost hFirst hOuter hcost
  obtain ⟨u, hu, select⟩ := firstStep hFirst hOuter hcost
  refine ⟨min u 1, lt_min hu one_pos, ?_⟩
  intro s b hs hb
  obtain ⟨C, K, D, cut, a, κ, Cd, cd, hCfirst, hCouter, hCScale, hExtExponent, hExtMass,
    hExtScale, hCd, hcd, hCut, hChart, hRead⟩ :=
    select s b.val b.property (hs.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  choose Wt hsf hbf hsz hbz hSupport hWeight hCov hExt hMargin hD using hChart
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
      scale_le := hCouter
      externalExponent_le := hExtExponent
      externalMass_le := hExtMass
      support_le := fun w => (hSupport (i w)).symm.le
      cut := fun w => cut (i w)
      cut_eq := fun w => ⟨(hCut (i w)).1.trans (hi w), (hCut (i w)).2.1, (hCut (i w)).2.2.1⟩
      family := fun w => K (i w)
      weights_eq := fun w => (hWeight (i w)).trans (hi w)
      covariance_eq := fun w => hCov (i w)
      exterior_eq := fun w y k => by rw [← hi w]; exact hExt (i w) y k
      sites := sites
      κMax := κ }
  refine ⟨S, fun w => D (i w), a, Cd, cd, rfl, rfl, rfl, hCfirst, hCScale, hExtScale, hCd, hcd,
    fun w => hD (i w), fun w => hSupport (i w), ?_, ?_⟩
  · intro w
    rw [← hi w]
    exact hMargin (i w)
  · filter_upwards [hRead] with β h βRange ξ hξ Q w L T
    exact h βRange ξ hξ Q (i w) L T sites

/-- Select a compact physical first step after the sampled and vacuum
calculi. The resulting record pays the vacuum degree at the same scale
used in the two-sided stopped-shell budget (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosI103SampledFirstStepWithShellReserve_of_compactCutoffs
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (Liq : CoefficientRgCompactLiquidWeightSet)
    {W : Set NormalizedLiquidWeight} (i : W → Liq.weights)
    (hi : ∀ w : W, (i w).val = w.val.toLiquidHoneycombWeights)
    (ε : ConditionalRGDegreeParameter) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (sites : ℕ ≃ HexCoord) (H κCap : ℝ) (hH : 0 < H) (hκCap : 0 < κCap) :
    ∃ extExponent extBound : ℝ, 0 < extBound ∧
    ∃ (I lo cPlanar η : ℝ) (C Cvac : JetFlowConstants),
      1 ≤ I ∧ 0 < lo ∧ 0 < cPlanar ∧ 0 < η ∧ C.κ ≤ κCap ∧
      C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ∧
      Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac ∧
    ∀ {dFirst dOuter cost ceiling : ℝ}, 0 < dFirst → 0 < dOuter → 0 ≤ cost → 0 < ceiling →
      ∃ S : HmsosSampledNormalizationFirstStep W dOuter extExponent extBound,
        S.sites = sites ∧ S.constants.scale ≤ dFirst ∧ S.s.val ≤ ceiling ∧ S.b.val ≤ ceiling ∧
        4 * Cvac.ρ * Real.sqrt S.s.val ≤ 4 / ε.val ∧
        (5 / 2 : ℝ) * C.ρ * Real.sqrt S.s.val < 4 / ε.val ∧
        (∃ εvac : ConditionalRGDegreeParameter, Cvac.ρ ≤ εvac.val⁻¹ ∧
          4 / εvac.val * Real.sqrt S.s.val ≤ 4 / ε.val) ∧
        ∀ (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar)
          (D : AdaptedInfraredCutoffData),
          S2PhysicalChart (S.exactZero w).toFast y D →
          Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo ∧
          ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
          ∀ history : SourceCriticalHistory,
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
            let g := criticalCausalShells (criticalHalfCutoff D)
              (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
              R.z R.Z false
            let ζ j := 1 + (R.z (j + 1) : ℂ)
            (∀ j, |R.z (j + 1)| ≤ η) →
              LastModeSampledF54ShellBudget D g ζ H lo C ∧
              (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
              ∀ j, ‖ζ j - 1‖ ≤ Cvac.ε₀ ∧
                SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j) := by
  obtain ⟨extExponent, extBound, support, _, hExt, hSupport, _, prepare⟩ :=
    hmsosI103SampledFirstStep_of_compactCutoffs F Liq i hi ε hρ hρε hexistence hparity sites
  obtain ⟨I, lo, cPlanar, η, scaleCap, C, Cvac, hI, hlo, hPlanar, hη, hScaleCap, hκ,
    hGram, hκVac, hDegree, hCalc, hCalcVac, hReserve, shells⟩ :=
    hmsosI103SampledShellBudget_of_supportBound support H κCap (4 / ε.val) hSupport hH hκCap
      (div_pos (by norm_num) ε.property.1)
  refine ⟨extExponent, extBound, hExt, I, lo, cPlanar, η, C, Cvac, hI, hlo, hPlanar, hη,
    hκ, hGram, hκVac, hDegree, hCalc, hCalcVac, ?_⟩
  intro dFirst dOuter cost ceiling hFirst hOuter hCost hCeiling
  obtain ⟨u, hu, select⟩ := prepare hFirst hOuter hCost
  let s : {x : ℝ // 0 < x} := ⟨min u (min scaleCap ceiling), lt_min hu (lt_min hScaleCap hCeiling)⟩
  have hsu : s.val ≤ u := min_le_left _ _
  obtain ⟨S, _, _, _, _, hs, hb, hsites, hFirst, hScale, _, _, _, _⟩ := select s s hsu hsu
  have hsCap : s.val ≤ scaleCap := (min_le_right _ _).trans (min_le_left _ _)
  have hsCeiling : s.val ≤ ceiling := (min_le_right _ _).trans (min_le_right _ _)
  have hBudget : 4 * Cvac.ρ * Real.sqrt S.s.val ≤ 4 / ε.val := by
    rw [hs]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsCap)
      (by positivity [Cvac.rho_ge_one])).trans hReserve
  have hρVac : 1 < Cvac.ρ := by linarith only [C.rho_ge_one, hDegree]
  let εvac : ConditionalRGDegreeParameter :=
    ⟨Cvac.ρ⁻¹, inv_pos.mpr (zero_lt_one.trans hρVac), inv_lt_one_of_one_lt₀ hρVac⟩
  have hTrim : 4 / εvac.val * Real.sqrt S.s.val ≤ 4 / ε.val := by
    simpa only [εvac, div_inv_eq_mul] using hBudget
  have hFlowReserve : (5 / 2 : ℝ) * C.ρ * Real.sqrt S.s.val < 4 / ε.val := by
    apply lt_of_lt_of_le _ hBudget
    refine mul_lt_mul_of_pos_right ?_ (Real.sqrt_pos.2 S.s.property)
    linarith only [C.rho_ge_one, hDegree]
  refine ⟨S, hsites, hFirst, by simpa only [hs] using hsCeiling,
    by simpa only [hb] using hsCeiling, hBudget, hFlowReserve,
    ⟨εvac, by rw [show εvac.val = Cvac.ρ⁻¹ from rfl, inv_inv], hTrim⟩, ?_⟩
  intro w y D hChart
  have hFamilyScale : (S.exactZero w).s₀ = s := (S.s_eq w).trans hs
  have hB : firstStepFamilyMovingSupportConstant (S.exactZero w).source ≤ support :=
    le_of_mul_le_mul_right (by simpa only [hFamilyScale, hScale] using S.support_le w) s.property
  have hScaleCap' : (S.exactZero w).s₀.val ≤ scaleCap := by rw [hFamilyScale]; exact hsCap
  exact (shells w.val.toLiquidHoneycombWeights (S.exactZero w).toFast (S.chart_eq w) hB
    hScaleCap').2 y D hChart

end TiltedIsing.Impl.Transfer
