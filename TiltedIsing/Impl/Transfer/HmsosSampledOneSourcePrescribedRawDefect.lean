-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformInitialDegreeDefect
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePrescribedTorusRooted
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectWindow
import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFullFootprint
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingDefectSummability
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFixedOutputSum
import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputChart
import TiltedIsing.Impl.RG.TorusFirstTreesBulkGlobalOutput
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDegreeWeight
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointMoments

/-! # The centered ultraviolet remainder at a prescribed line exponent -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped BigOperators ENNReal Topology

/-- The planar windows inherit half of the prescribed finite-torus line
exponent, with the same temperature rate (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
private theorem coefficientRgMovingBulkSourceRootedDefectWindow_uniform_of_prescribedExponent
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights,
      FirstStepFamilyData (DressedSourceParameter (F i).s₀.val (F i).bStar) C)
    (hweight : ∀ i, (K i).weights = i.val)
    (hsmall : ∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights)
    (P₀ c : ℝ) (hP₀ : 0 < P₀) (hc : 0 ≤ c)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w)
    (hmargin : c * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32)
    (s : ℝ) (hs : 0 < s) (hsrow : 2 * s ≤ C.rowExponent)
    (hsext : 3 * s ≤ C.externalExponent) (hsone : 3 * s ≤ 1)
    (hsgeometry : 6 * s ≤ P₀ / 16) :
    let a := s / 2
    let rate := min family.c₀ ((3 * P₀ / 32) * family.c₀)
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
      ∀ hβ : β ∈ D.betaRange,
      ∀ (i : W.weights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (_split : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2*C.scale) k) →
      ∀ (T : ℕ → RGTorusShape) (_hT : ∀ n, T n ∈ D.tori),
        Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (E : TorusFirstTreesPlanarSourceEdge)
        (sites : ℕ ≃ HexCoord) (d : ℕ) (H : Finset (Fin (2*d))) (V : Finset (Finset (Fin (2*d)))),
        let site := firstTreeWindowSite sites d
        let planar U := torusFirstTreesMovingMarkedPlanarTerm D β ξ (K i) q L M c E site U
        H.image (torusFirstTreesMovingPhysicalOutput site) = {E.val.1, E.val.2} →
        (∀ U ∈ V, U.Nonempty) →
        (∑ U ∈ V, ENNReal.ofReal (‖(∑' i, planar U i) - planar U ⟨0, fun _ => .inr E⟩‖ *
          Real.exp (a * anchoredTreeLength ((H ∪ U).image (firstTreeWindowOutput sites d))))) ≤
          ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5))) := by
  obtain ⟨M₀, hM₀, hOrdinary⟩ :=
    coefficientRgTorusMovingSourceRootedDerivativeRate_uniform_of_prescribedExponent
      family hparity hexistence W F K hweight hsmall P₀ c hP₀ hc hpressure hmargin
      s hs hsrow hsext hsone hsgeometry
  let η := P₀ / 32
  have hη : 0 < η := div_pos hP₀ (by norm_num)
  obtain ⟨s', η', ρ, hs', hη', hρ, _, hFull⟩ :=
    coefficientRgMovingFullFootprintRootedMass_uniform_of_externalInputs
      family hparity hexistence W F K hweight hsmall P₀ c hP₀ hc hpressure hmargin
  let a := s/2
  have ha : 0 < a := half_pos hs
  change ∃ B : ℝ, 0 < B ∧ _
  refine ⟨M₀, hM₀, ?_⟩
  filter_upwards [hOrdinary, hFull] with β hOr hFu
  intro D hβ i ξ hξ split q hfast hmu hprofile T hT hscale L M E sites d H V site planar hH hne
  obtain ⟨N, hN⟩ := hOr hβ
  obtain ⟨N', B', hB', hN'⟩ := hFu hβ
  have hlargeN : ∀ᶠ n : ℕ in atTop, N ≤ (T n).scale :=
    (tendsto_atTop.mp hscale (N : ℝ)).mono fun _ hn => by exact_mod_cast hn
  have hlargeN' : ∀ᶠ n : ℕ in atTop, N' ≤ (T n).scale :=
    (tendsto_atTop.mp hscale (N' : ℝ)).mono fun _ hn => by exact_mod_cast hn
  let base (n : ℕ) (x : TorusFirstTreesInput (T n) Finset.univ) :=
    torusFirstTreesPatchInputSign (torusFirstTreesInputPattern x) *
      torusFirstTreesMovingInputActivity D β ξ (hT n) x
  let fast := movingFastCovarianceSymbol (sourceFastSetup (F i) q)
  let slow := (K i).externalMultiplier q
  let rB := c / Real.sqrt C.scale
  let rW := c * Real.sqrt C.scale
  let pos := torusFirstTreesMovingPhysicalOutput site
  let y : TorusFirstTreesMovingTwist := ⟨fun _ => 1, by simp⟩
  let rate := min family.c₀ ((3 * P₀ / 32) * family.c₀)
  let B := ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5)))
  have hbound (n : ℕ) (hn : N' ≤ (T n).scale) (tw : TorusFirstTreesMovingTwist) (root' : HexVertex)
      (e : ℕ) (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice (T n).basis)) :
      torusFirstTreesMovingFullFootprintRootedMass (K i).weights tw.val fast slow rB rW
        s' η' ρ out (base n) (quotientHex (rgPeriodLattice (T n).basis) root') ≤ B' :=
    (hN' i ξ hξ split (T n) (hT n) hn tw.val tw.property.1 tw.property.2.1
      tw.property.2.2 q hfast hmu hprofile Finset.univ e out _).1
  have hfixed : TorusFirstTreesMovingMarkedFixedOutputAt D β ξ (F i) (K i) q c ρ := by
    intro T₁ hT₁ hscale₁ L₁ M₁ E₁ d₁ site₁ U₁ hinj₁ root₁ hroot₁
    refine torusFirstTrees_movingMarkedFixedOutputSum_of_reservedMass D T₁ hT₁ hscale₁
      β hβ ξ hξ (F i) (K i) q hfast (hsmall i) hprofile L₁ M₁ c s' η' ρ hs' hη' hρ E₁ site₁ U₁
      hinj₁ root₁ hroot₁ B' hB' ?_
    filter_upwards [tendsto_atTop.mp hscale₁ (N' : ℝ)] with n hn
    intro tw e out
    exact (hN' i ξ hξ split (T₁ n) (hT₁ n) (by exact_mod_cast hn) tw.val
      tw.property.1 tw.property.2.1 tw.property.2.2 q hfast hmu hprofile Finset.univ e out _).1
  refine torusFirstTrees_movingBulkSourceRootedDefectWindow_le_of_reserve D T hT hscale β hβ ξ hξ
    (F i) (K i) q hfast (hsmall i) hprofile L M c ρ a s η hρ ha.le (by dsimp [a]; linarith) hη.le
    hfixed E sites d H V B ENNReal.ofReal_ne_top hH hne ?_ ?_
  · have hinj : Function.Injective pos := torusFirstTrees_bulkOutput_window_inj sites d
    have hchart := torusFirstTrees_bulkOutputChart_eventually D T hT hscale {E} pos hinj
    filter_upwards [hchart, hlargeN'] with n hchartn hn
    intro U hU
    obtain ⟨_, out, f, hf⟩ := hchartn
    let Γ := rgPeriodLattice (T n).basis
    obtain ⟨j, hj⟩ := hne U hU
    let root := pos j
    have himage : (U.image f).image out = (U.image pos).image (quotientHex Γ) := by
      rw [Finset.image_image, hf, Finset.image_image]
    have hpin : out.symm (quotientHex Γ root) ∈ U.image f := by
      have hr : quotientHex Γ root ∈ (U.image f).image out := by
        rw [himage]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj)
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hr
      rwa [← he, out.symm_apply_apply]
    exact (torusFirstTrees_movingWindowMarkedNorm_summable_of_reservedMass (K i).weights y.val
      fast slow rB rW s' η' ρ hs'.le hη'.le hρ out f pos hf (base n)
      (quotientHex Γ root) (rgPlanarEdgeOrbit (T n) E.val) U hpin
      (ne_top_of_le_ne_top hB' (hbound n hn y root _ out))).of_norm
  · filter_upwards [hlargeN] with n hn
    intro e out
    exact hN i ξ hξ split (T n) (hT n) hn y.val y.property.1 y.property.2.1
      y.property.2.2 q hfast hmu hprofile Finset.univ e out _

/-- The whole planar one-edge defect retains the prescribed window
exponent and the finite-torus temperature rate (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
private theorem coefficientRgMovingBulkSourceRootedDefectRate_uniform_of_prescribedExponent
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights,
      FirstStepFamilyData (DressedSourceParameter (F i).s₀.val (F i).bStar) C)
    (hweight : ∀ i, (K i).weights = i.val)
    (hsmall : ∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights)
    (c : ℝ) (hc : 0 ≤ c) {P₀ E a₀ : ℝ}
    (hmargin : c * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32)
    (hspatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
      (fun i => freeDimerPressure (K i).weights) 1 P₀ C.scale C.ordinaryMass E
      a₀ C.externalMass C.rowMass)
    (s : ℝ) (hs : 0 < s) (hsrow : 2 * s ≤ C.rowExponent)
    (hsext : 3 * s ≤ C.externalExponent) (hsone : 3 * s ≤ 1)
    (hsgeometry : 6 * s ≤ P₀ / 16) :
    let a := s / 2
    let rate := min family.c₀ ((3 * P₀ / 32) * family.c₀)
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
      ∀ (hβ : β ∈ D.betaRange) (i : W.weights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2*C.scale) k) →
      ∀ (T : ℕ → RGTorusShape) (_hT : ∀ n, T n ∈ D.tori),
        Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (E : TorusFirstTreesPlanarSourceEdge),
        (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
          ENNReal.ofReal (‖movingFirstStepBulkKernel Q (K i) L M sites q S.val
              (Finsupp.single E.toFirstSourceEdge 1) -
            movingFirstStepBareSingleEdge D β ξ (K i) q L M sites E S.val‖ * c ^ S.val.card *
            Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
          ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5))) := by
  have hpressure (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
      P₀ ≤ freeDimerPressure w := by
    exact (hspatial.numerical.pressure ⟨w, hw⟩).trans_eq
      (congrArg freeDimerPressure (hweight ⟨w, hw⟩))
  obtain ⟨M₀, hM₀, hwin⟩ :=
    coefficientRgMovingBulkSourceRootedDefectWindow_uniform_of_prescribedExponent family hparity
      hexistence W F K hweight hsmall P₀ c hspatial.numerical.pressure_pos
      hc hpressure hmargin s hs hsrow hsext hsone hsgeometry
  obtain ⟨R, hR, hsum⟩ :=
    coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
      hexistence hparity K family hspatial
  change ∃ B : ℝ, 0 < B ∧ _
  refine ⟨M₀, hM₀, ?_⟩
  filter_upwards [hwin, hsum] with β hwinβ hsumβ
  intro D hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M sites E
  have hsum' := hsumβ hβ ξ hξ Q i q L M sites {E.toFirstSourceEdge}
  have h := movingFirstStepBulkKernel_singleEdge_sourceRootedDefectMass_le_of_window
    Q (K i) q L M sites E R hR hsum' (s / 2) c hc _
    (fun d H V => hwinβ hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M E sites d H V)
  exact h

/-- The centered raw remainder bound at one quarter of the prescribed
finite-torus line exponent. Half of the planar exponent pays the two
spatial moments (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem coefficientRgMovingSourceRootedRawDegreeRate_uniform_of_prescribedExponent
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights,
      FirstStepFamilyData (DressedSourceParameter (F i).s₀.val (F i).bStar) C)
    (hweight : ∀ i, (K i).weights = i.val)
    (hsmall : ∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights)
    {cDeg P₀ E a₀ : ℝ} (hcDeg : 0 < cDeg)
    (hmargin : cDeg * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32)
    (hspatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
      (fun i => freeDimerPressure (K i).weights) 1 P₀ C.scale C.ordinaryMass E
      a₀ C.externalMass C.rowMass)
    (sLine : ℝ) (hLine : 0 < sLine) (hLineRow : 2 * sLine ≤ C.rowExponent)
    (hLineExt : 3 * sLine ≤ C.externalExponent) (hLineOne : 3 * sLine ≤ 1)
    (hLinePressure : 6 * sLine ≤ P₀ / 16) :
    let b := sLine / 4
    let rate := min family.c₀ ((3 * P₀ / 32) * family.c₀)
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
      ∀ (hβ : β ∈ D.betaRange) (i : W.weights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2*C.scale) k) →
      ∀ (T : ℕ → RGTorusShape) (_hT : ∀ n, T n ∈ D.tori),
        Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ)
        (s κ ρ : ℝ), 0 < s → s ≤ 1 → 0 ≤ κ → 0 ≤ ρ → 2 * ρ ≤ cDeg → κ * Real.sqrt s ≤ b →
        torusFirstTrees_sourceRootedRawMass E
          (fun S => movingFirstStepBulkKernel Q (K i) L M sites q S (Finsupp.single E.toFirstSourceEdge 1) -
            movingFirstStepBareSingleEdge D β ξ (K i) q L M sites E S) p κ ρ s ≤
          ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5))) := by
  obtain ⟨M₀, hM₀, hbound⟩ :=
    coefficientRgMovingBulkSourceRootedDefectRate_uniform_of_prescribedExponent
      family hparity hexistence W F K hweight hsmall cDeg hcDeg.le hmargin hspatial
      sLine hLine hLineRow hLineExt hLineOne hLinePressure
  let a := sLine / 2
  let b := sLine / 4
  let rate := min family.c₀ ((3 * P₀ / 32) * family.c₀)
  have hb : 0 < b := by positivity
  let C₀ : ℝ := 1+4/b^2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  change ∃ B : ℝ, 0 < B ∧ _
  refine ⟨C₀ * M₀, mul_pos hC₀ hM₀, ?_⟩
  filter_upwards [hbound] with β hboundβ
  intro D hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M sites E p s κ ρ hs hs₁ hκ hρ hρ₁ hκb
  let K₀ S := movingFirstStepBulkKernel Q (K i) L M sites q S (Finsupp.single E.toFirstSourceEdge 1) -
    movingFirstStepBareSingleEdge D β ξ (K i) q L M sites E S
  have h := hboundβ hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M sites E
  refine (torusFirstTrees_sourceRootedRawMass_le_of_degreeWeightedSupportMass
    E K₀ p hs hs₁ hκ hρ hcDeg hρ₁ hκb).trans ?_
  have hdecay : ENNReal.ofReal (C₀*M₀ * Real.exp (-rate * Real.rpow β (2/5))) =
      ENNReal.ofReal C₀ * ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5))) := by
    rw [mul_assoc, ENNReal.ofReal_mul hC₀.le]
  rw [hdecay]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h bot_le)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro S
  let W := torusFirstTreesSourceOccurrenceSupport E ∪ S.val
  let z := anchoredTreeLength W
  have hW : W.Nonempty := S.property.2.mono Finset.subset_union_right
  obtain ⟨G, _, hG, _⟩ := anchoredTreeLength_attains_minimum W hW
  have hz : 0 ≤ z := by
    dsimp [z]
    rw [hG]
    apply Finset.sum_nonneg
    intro e _
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_mul hC₀.le]
  apply ENNReal.ofReal_le_ofReal
  change ‖K₀ S.val‖ * cDeg ^ S.val.card * ((1 + 2 * z ^ 2) * Real.exp (b * z)) ≤
    C₀ * (‖K₀ S.val‖ * cDeg ^ S.val.card * Real.exp (a * z))
  rw [mul_left_comm C₀]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (pow_nonneg hcDeg.le _))
  have hpow := initialEndpoint_weightedMoment 2 b b z hb hz
  have hba : b + b = a := by dsimp [a, b]; ring
  rw [hba] at hpow
  have he : Real.exp (b*z) ≤ Real.exp (a*z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz)
  calc
    _ = Real.exp (b*z) + 2 * (z^2 * Real.exp (b*z)) := by ring
    _ ≤ Real.exp (a*z) + 2 * (((2 : ℝ) / b^2) * Real.exp (a*z)) :=
      add_le_add he (mul_le_mul_of_nonneg_left (by simpa using hpow) (by norm_num))
    _ = _ := by dsimp [C₀]; ring

end TiltedIsing.Impl.RG
