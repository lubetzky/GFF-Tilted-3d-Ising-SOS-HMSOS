-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedGlobal
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectWindow
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMixedSource
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceSummable

/-! # Temperature decay of the signed bulk one-edge derivative defect -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal Topology

/-- The same source radius gives double summability for every moving
class on the temperature slices, for any finite source support. -/
theorem coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (family : TemperatureIndexedFamily Ξ)
    {P₀ d G E a₀ M R₀ : ℝ}
    (hspatial : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M R₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (family.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (family.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ)
        (i : ι) (q : α i) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (J : Finset FirstSourceEdge),
        MovingFirstStepSourceDoubleSummable Q (K i) L M sites q R J := by
  obtain ⟨u, a', R, hu, ha', _, _, hR, _, L₀, T₀, M₁, hM₁, hcriterion⟩ :=
    coefficientRgSourceCombinedSpatial_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K family hspatial
  refine ⟨R, hR, ?_⟩
  filter_upwards [hcriterion] with β hβcriterion
  intro hβ ξ hξ Q i y L' T' sites J
  let D := K i
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet, hseries⟩ := hβcriterion hβ ξ hξ Q i y W B hgram (fun _ => 1) (by simp)
  have hsum :
      MovingFirstStepSourceDoubleSummable Q D L' T' sites y R J :=
    movingFirstStepSourceDoubleSummable_of_finiteCarrierCriterion
      Q D L₀ L' (T₀ i) T' sites y J ha'.le hM₁ W B hgram hdet
      (hseries J
        (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0)
        (fun e => if e ∈ J then (R : ℂ) else 0)
        (fun edge => movingSource_edgeSource_real_norm_le J hR.le edge)
        (fun e he => by simp [he, abs_of_pos hR]))
  exact hsum

/-- The signed planar one-edge coefficient minus its bare value has
exponentially small degree-weighted source-rooted mass, with a common temperature
threshold, spatial exponent, and rate across the compact moving classes
(Lemma 5.30 [`lem:source-endpoints-localization`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingBulkSourceRootedDefectRate_uniform_of_externalInputs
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
      a₀ C.externalMass C.rowMass) :
    ∃ a rate M₀ : ℝ, 0 < a ∧ 0 < rate ∧ 0 < M₀ ∧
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
  obtain ⟨a, rate, M₀, ha, hr, hM₀, hwin⟩ :=
    coefficientRgMovingBulkSourceRootedDefectWindow_uniform_of_externalInputs family hparity
      hexistence W F K hweight hsmall P₀ c hspatial.numerical.pressure_pos
      hc hpressure hmargin
  obtain ⟨R, hR, hsum⟩ :=
    coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
      hexistence hparity K family hspatial
  refine ⟨a, rate, M₀, ha, hr, hM₀, ?_⟩
  filter_upwards [hwin, hsum] with β hwinβ hsumβ
  intro D hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M sites E
  have hsum' := hsumβ hβ ξ hξ Q i q L M sites {E.toFirstSourceEdge}
  have h := movingFirstStepBulkKernel_singleEdge_sourceRootedDefectMass_le_of_window
    Q (K i) q L M sites E R hR hsum' a c hc _
    (fun d H V => hwinβ hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L M E sites d H V)
  exact h

end TiltedIsing.Impl.RG
