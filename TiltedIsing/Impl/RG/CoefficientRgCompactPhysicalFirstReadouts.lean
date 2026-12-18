-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
public import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynClass
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalFirstStep
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationQuartic
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightCriticalInput
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Compact-uniform first-step jets for physical matching -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge
open scoped ComplexConjugate ENNReal

/-- The signed moving covariance is real for every witnessed Kasteleyn
source, with the same physical momentum reflection (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
private theorem witnessedKasteleynFastKernel_real
    (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hμ : ∀ y, (sourceFastSetup F y).mu = kasteleynSymbol w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (x : HexCoord) :
    conj (dressedSourceFastSpatialMatrixElement F y x) =
      dressedSourceFastSpatialMatrixElement F y x := by
  have hsym (k : ℝ × ℝ) :
      movingFastCovarianceSymbol (sourceFastSetup F y) (-k) =
        conj (movingFastCovarianceSymbol (sourceFastSetup F y) k) := by
    have hcut : physicalDispersionCutoff (sourceFastSetup F y) (-k) =
        physicalDispersionCutoff (sourceFastSetup F y) k := F.physicalCutoff_even y k
    unfold movingFastCovarianceSymbol
    rw [hcut]
    simp only [hμ y, firstIntegration_symbol_conj]
    by_cases hz : kasteleynSymbol w k = 0
    · simp [hz]
    · have hz' : conj (kasteleynSymbol w k) ≠ 0 := by simpa using hz
      simp [hz, hz']
  have he := firstStepFamilyMoving_normalizedInverse F y x
  exact (congrArg conj he).trans ((firstIntegrationNormalizedInverse_real hsym x).trans he.symm)

/-- At every fixed weight of a compact set, the outer physical cutoff,
signed first integration, and its initial jets use one scale below a
prescribed positive cap and the same moving class. The endpoint and matching-map bounds share a
temperature amplitude. The continuity here is in the physical
parameter at each fixed weight (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgCompactPhysicalFirstReadouts_of_externalInputs_and_cap
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (W : CoefficientRgCompactLiquidWeightSet)
    (ε : ConditionalRGDegreeParameter) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ extExponent extBound support extLower : ℝ, 0 < extBound ∧ 0 < support ∧ 0 < extLower ∧
    ∀ cap : ℝ, 0 < cap →
    ∃ u : ℝ, 0 < u ∧ ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b),
      s.val ≤ u → b ≤ u →
      ∃ (C : FirstStepFamilyConstants)
        (K : W.weights → FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (D : W.weights → DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
        (a κ : {x : ℝ // 0 < x}) (Cd cd : ℝ),
        C.scale ≤ cap ∧ C.scale = support * s.val ∧
        C.externalExponent ≤ extExponent ∧ C.externalMass ≤ extBound ∧
        C.externalExponent = extLower * Real.sqrt s.val ∧
        0 < Cd ∧ 0 < cd ∧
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
  classical
  let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨extExponent, extBound, support, extLower, hExtBound, hSupport, hExtLower, hcap⟩ :=
    coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes_of_cap
      W c.property.le
  refine ⟨extExponent, extBound, support, extLower, hExtBound, hSupport, hExtLower,
    fun cap hCapPos => ?_⟩
  obtain ⟨u, hu, hK⟩ := hcap cap hCapPos
  refine ⟨min u 1, lt_min hu zero_lt_one, ?_⟩
  intro s b hb hs hb'
  have hs₁ : s.val ≤ 1 := hs.trans (min_le_right _ _)
  obtain ⟨C, K, _, _, _, hCcap, hCScale, hExtExponent, hExtMass, hExtScale, hspatial, _, _, hclass⟩ :=
    hK s (hs.trans (min_le_left _ _)) b hb (hb'.trans (min_le_left _ _))
  choose Wt hsf hbf hsz hbz ho hscale hw hcov hprofile hfat hboundary hsep using hclass
  let fast (i : W.weights) := kasteleynMovingFastFamilyOf i.val (Wt i) s b hb (hsf i) (hbf i)
  let exactFamily (i : W.weights) : DressedDispersionSourceExactZeroFamily :=
    { source := (fast i).source
      s₀ := s
      bStar := b
      bStar_pos := hb
      s₀_small := hsz i
      bStar_small := hbz i }
  choose D hD using fun i => coefficientRgMovingOuterCutoffs_s2PhysicalChart_of_scale (exactFamily i) (ho i)
  have hchart (i : W.weights) (y : DressedSourceParameter s.val b) :
      S2PhysicalChart (fast i) y (D i y) := hD i y
  let y₀ : DressedSourceParameter s.val b := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg hb.le s.property.le⟩
  have hfast (i : W.weights) (x : HexCoord) : Continuous fun y => (K i).covariance.kernel y x :=
    ((fast i).fastFixedSpatialContinuity x).congr fun y => (hcov i y x).symm
  have hext (i : W.weights) (y : DressedSourceParameter s.val b) :
      (K i).externalMultiplier y = (K i).externalMultiplier y₀ := by
    ext k
    rw [hprofile i y, hprofile i y₀]
  have hcont := coefficientRgMovingFirstStep_continuous_uniform_of_spatialInputs
    hexistence hparity K family hc hspatial (fun _ => y₀) hfast hext
  obtain ⟨a, E, cd, hE, hcd, hrate⟩ := coefficientRgMovingFirstStep_anchoredRate_uniform_of_spatialInputs
    hexistence hparity K family c.property hspatial
  obtain ⟨hκ, hη, hmargin⟩ := initialEndpoint_spatialChoices a.val s.val a.property s.property hs₁
  let κ : {x : ℝ // 0 < x} := ⟨a.val / 8, hκ⟩
  let η := a.val / 2
  let B := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity [s.property]
  obtain ⟨J, hJ, hreadouts⟩ := coefficientRgMovingFirstStep_matchingFields_of_signedBounds a c s
  obtain ⟨Tquartic, _, hquartic⟩ := movingFirstStep_quarticReadout_of_anchoredNorm a c
  let amplitude := max B (max J Tquartic)
  let Cd := amplitude * E
  refine ⟨C, K, D, a, κ, Cd, cd, hCcap, hCScale, hExtExponent, hExtMass, hExtScale,
    mul_pos (hB.trans_le (le_max_left _ _)) hE, hcd,
    fun i => ⟨Wt i, hsf i, hbf i, hsz i, hbz i, hscale i, hw i, hcov i, hprofile i, hfat i, hchart i⟩, ?_⟩
  filter_upwards [hcont, hrate] with β hcont hrate
  intro hβ ξ hξ Q i L T sites c' d
  let V := fun y => movingFirstStepSignedKernel Q (K i) L T 1 sites y
  let t := E * Real.exp (-cd * Real.rpow β (2 / 5))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbound (y) : anchoredKernelNorm (V y) a c ≤ ENNReal.ofReal t :=
    hrate hβ ξ hξ Q i y L T sites
  have hp (y) (w w' : Fin 2) (hne : w ≠ w') :
      2 * s.val < momentumTorusDistance ((D i y).shell.p w) ((D i y).shell.p w') := by
    have hsep := (D i y).shell.zero_separation
    rw [(hchart i y).1] at hsep
    change 8 * s.val < momentumTorusDistance ((D i y).shell.p 0) ((D i y).shell.p 1) at hsep
    have hsmall : 2 * s.val < 8 * s.val := by linarith [s.property]
    fin_cases w <;> fin_cases w'
    · exact (hne rfl).elim
    · exact hsmall.trans hsep
    · exact hsmall.trans (by rwa [momentumTorusDistance_comm])
    · exact (hne rfl).elim
  have hpCont (w : Fin 2) : Continuous fun y => (D i y).shell.p w :=
    (movingFirstStepFermiPoints_continuous (fast i) w).congr fun y => congrFun (hchart i y).2.1.symm w
  have hreal (y) (S) : conj (V y S) = V y S := by
    apply movingFirstStepSignedKernel_real_of_kernels Q (K i) y
    · intro x
      rw [hcov i y x]
      exact witnessedKasteleynFastKernel_real i.val (fast i)
        (kasteleynMovingFastFamilyOf_mu i.val (Wt i) s b hb (hsf i) (hbf i)) y x
    · intro x
      rw [(K i).external_fourier, show (K i).externalMultiplier y =
        firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) from
          funext (hprofile i y)]
      exact movingFirstStepExternalKernel_real i.val (by positivity [C.scale_pos])
        (by linarith [hboundary i, firstIntegrationBoundaryScale_pos i.val]) x
  obtain ⟨hσ, hg, hsmall, hlocalReal⟩ := hreadouts Q L T sites (K i) (D i) s hp t ht
    (hcont hβ ξ hξ Q i L T sites) (hpCont 0) (fun y => (D i y).opposite_zeros) hreal hbound
  let hK y := ((hbound y).trans_lt ENNReal.ofReal_lt_top).ne
  let U y := movingFirstStepPhysicalInteraction Q L T (K i) y sites a c s (D i y).shell.p (hp y) (hK y)
  have hrate' (M : ℝ) (hM : M ≤ amplitude) : M * t ≤ d := by
    change M * (E * Real.exp (-cd * Real.rpow β (2 / 5))) ≤
      (amplitude * E) * Real.exp (-cd * Real.rpow β (2 / 5))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hM ht
  obtain ⟨htc, htSmall⟩ := hquartic V (fun y ω => -(D i y).shell.p ω)
    (hcont hβ ξ hξ Q i L T sites) (fun w => (hpCont w).neg) t ht hbound
  have hq y : (∑' x : RGAnchoredPositionTuple 3,
      initialEndpoint_fermiKernel (V y) (fun w => -(D i y).shell.p w) 4 rgLocalQuarticLabels x.val) =
      (U y).toJetKernel.symbol 3 id 0 :=
    (movingFirstStep_quarticReadout_eq_of_reflectedLattice (U y) (V y) (fun _ _ _ => rfl)).symm
  refine ⟨hp, hK, fun y => ?_, hσ, hg,
    fun y => (hsmall y).trans (hrate' J ((le_max_left _ _).trans (le_max_right _ _))),
    hlocalReal, ?_, ?_, ?_⟩
  · have h := coefficientRgMovingEndpointBoundsAt_of_anchored (U y) (V y)
      (fun _ _ _ => rfl) a c ε s κ η ρ t hs₁ hη hmargin le_rfl hρ hρε (hbound y)
    have hle := ENNReal.ofReal_le_ofReal (hrate' B (le_max_left _ _))
    exact ⟨h.1.trans hle, h.2.1.trans hle, h.2.2⟩
  · exact Complex.continuous_re.comp (htc.congr hq)
  · exact fun y => movingFirstStep_physicalReal_of_signedCoefficients (U y) (V y)
      (fun _ _ _ => rfl) (hreal y) (D i y).opposite_zeros
  · intro y
    change |((U y).toJetKernel.symbol 3 id 0).re| ≤ d
    rw [← hq y]
    exact (Complex.abs_re_le_norm _).trans
      ((htSmall y).trans (hrate' Tquartic ((le_max_right _ _).trans (le_max_right _ _))))

/-- At every fixed weight of a compact set, the outer physical cutoff,
signed first integration, and its initial jets use one scale and the
same moving class. The endpoint and matching-map bounds share a
temperature amplitude. The continuity here is in the physical
parameter at each fixed weight (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgCompactPhysicalFirstReadouts_of_externalInputs
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (W : CoefficientRgCompactLiquidWeightSet)
    (ε : ConditionalRGDegreeParameter) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ u : ℝ, 0 < u ∧ ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b),
      s.val ≤ u → b ≤ u →
      ∃ (C : FirstStepFamilyConstants)
        (K : W.weights → FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (D : W.weights → DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
        (a κ : {x : ℝ // 0 < x}) (Cd cd : ℝ),
        0 < Cd ∧ 0 < cd ∧
        (∀ i : W.weights,
          ∃ (Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val))
            (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt))
            (hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt)),
          let fast := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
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
  obtain ⟨_, _, _, _, _, _, _, hcap⟩ := coefficientRgCompactPhysicalFirstReadouts_of_externalInputs_and_cap
    family W ε hρ hρε hexistence hparity
  obtain ⟨u, hu, h⟩ := hcap 1 one_pos
  refine ⟨u, hu, fun s b hb hs hbs => ?_⟩
  obtain ⟨C, K, D, a, κ, Cd, cd, _, _, _, _, _, hCd, hcd, hphysical, hreadouts⟩ := h s b hb hs hbs
  refine ⟨C, K, D, a, κ, Cd, cd, hCd, hcd, ?_, hreadouts⟩
  intro i
  obtain ⟨Wt, hsf, hbf, _, _, hdata⟩ := hphysical i
  exact ⟨Wt, hsf, hbf, hdata⟩

end TiltedIsing.Impl.RG
