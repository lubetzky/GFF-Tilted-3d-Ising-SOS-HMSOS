-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingInitialDefect
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDegreeWeight
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointMoments

/-! # The compact-uniform initial defect at the running degree weight -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal Topology

/-- The compact-uniform one-edge defect estimate in the centered raw
remainder weight. The initial degree parameter pays for every running
radius with `2 * ρ ≤ cDeg`, and a smaller exponent pays for the spatial moment
(Lemma 5.30 [`lem:source-endpoints-localization`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingSourceRootedRawDegreeRate_uniform_of_externalInputs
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
      a₀ C.externalMass C.rowMass) :
    ∃ b rate M₀ : ℝ, 0 < b ∧ 0 < rate ∧ 0 < M₀ ∧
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
  obtain ⟨a, rate, M₀, ha, hr, hM₀, hbound⟩ :=
    coefficientRgMovingBulkSourceRootedDefectRate_uniform_of_externalInputs
      family hparity hexistence W F K hweight hsmall cDeg hcDeg.le hmargin hspatial
  let b := a/2
  have hb : 0 < b := half_pos ha
  let C₀ : ℝ := 1+4/b^2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨b, rate, C₀*M₀, hb, hr, mul_pos hC₀ hM₀, ?_⟩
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
  have hba : b + b = a := by dsimp [b]; ring
  rw [hba] at hpow
  have he : Real.exp (b*z) ≤ Real.exp (a*z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz)
  calc
    _ = Real.exp (b*z) + 2 * (z^2 * Real.exp (b*z)) := by ring
    _ ≤ Real.exp (a*z) + 2 * (((2 : ℝ) / b^2) * Real.exp (a*z)) :=
      add_le_add he (mul_le_mul_of_nonneg_left (by simpa using hpow) (by norm_num))
    _ = _ := by dsimp [C₀]; ring

/-- The actual centered derivative minus its bare part is an element of
the running remainder space with a compact-uniform temperature bound
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingSourceInitialDefectLpDegreeRate_uniform_of_externalInputs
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
      a₀ C.externalMass C.rowMass) :
    ∃ b rate M₀ : ℝ, 0 < b ∧ 0 < rate ∧ 0 < M₀ ∧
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
        let w := movingFirstStepBulkKernel Q (K i) L M sites q
        let bare := movingFirstStepBareSingleEdge D β ξ (K i) q L M sites E
        let e := E.toFirstSourceEdge
        let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
        ∀ (a c : {x : ℝ // 0 < x}) (ρA : NNReal), 0 < ρA →
          firstBulkSourceMarkedNorm w a c ρA < ⊤ →
        ∃ L₀ : SourceRGRawSourceSpace,
          (∀ i : SourceRGRawSourceIndex, L₀ i =
            (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
              (deriv (fun t => coefficientRgFirstStepCenteredSourceField w p e t (2*i.1+2) i.2.1 i.2.2) 0 -
                coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare p) (2*i.1+2) i.2.1
                  (fun j => i.2.2 j + u))) ∧ ‖L₀‖ ≤ M₀ * Real.exp (-rate * Real.rpow β (2/5)) := by
  obtain ⟨b, rate, M₀, hb, hrate, hM₀, hmass⟩ :=
    coefficientRgMovingSourceRootedRawDegreeRate_uniform_of_externalInputs
      family hparity hexistence W F K hweight hsmall hcDeg hmargin hspatial
  refine ⟨b, rate, M₀, hb, hrate, hM₀, ?_⟩
  filter_upwards [hmass] with β hmassβ
  intro D hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M sites E p s κ ρ hs hs₁ hκ hρ hρ₁ hκb
    w bare e u a c ρA hρA hw
  let difference S := w S (Finsupp.single e 1) - bare S
  let δ := M₀ * Real.exp (-rate * Real.rpow β (2/5))
  have h : torusFirstTrees_sourceRootedRawMass E difference p κ ρ s ≤ ENNReal.ofReal δ :=
    hmassβ hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M sites E p s κ ρ hs hs₁ hκ hρ hρ₁ hκb
  obtain ⟨L₀, hL, hLn⟩ := torusFirstTrees_sourceRootedRawCoordinate_memLp_of_mass
    E difference p hρ hs.le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨L₀, ?_, ?_⟩
  · intro i
    rw [hL]
    exact torusFirstTrees_sourceRootedRawCoordinate_eq_initialDefect_of_markedNorm
      E w bare p a c ρA hρA hw κ ρ s i
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ δ)).mp
    exact hLn.le.trans h

end TiltedIsing.Impl.RG
