-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformInitialDegreeDefect
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareGlobal
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialFlowState
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareRadius

/-! # Uniform initial interacting and bare states for the marked flow -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal Topology

/-- For the same moving classes and the actual source derivative, the initial
interacting and bare states have distance at most a compact-uniform constant
times the matched decay at every running radius paid by the initial
degree reserve. The matched exponent is chosen at most the first-step rate (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMatchedInitialSourceStates_uniform_of_degreeReserve_and_externalInputs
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
        (E : TorusFirstTreesPlanarSourceEdge)
        {Dsp : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
        (O : CoefficientRgMatchedBulkFlowOutput Dsp κFlow ρFlow)
        (κ ρ : ℝ), O.beta = β → O.movingExponent ≤ rate →
        0 ≤ κ → 0 ≤ ρ → 2 * ρ ≤ cDeg → infraredScale Dsp.shell 0 ≤ 1 →
        κ * Real.sqrt (infraredScale Dsp.shell 0) ≤ min b (C.externalExponent / 4) →
        let w := movingFirstStepBulkKernel Q (K i) L M sites q
        let bare := movingFirstStepBareSingleEdge D β ξ (K i) q L M sites E
        let e := E.toFirstSourceEdge
        let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
        let weight (k : SourceRGRawSourceIndex) :=
          (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale Dsp.shell 0) k : ℂ)
        ∃ free state : SourceRGRawSourceSpace,
          (∀ k : SourceRGRawSourceIndex, free k = weight k *
            coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare Dsp.shell.p)
              (2 * k.1 + 2) k.2.1 (fun j => k.2.2 j + u)) ∧
          (∀ k : SourceRGRawSourceIndex, state k = weight k *
            sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference Dsp O.normalizedShells
              O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w Dsp.shell.p) 0)
              (fun _ => 1) (2 * k.1 + 2) k.2.1 (fun j => k.2.2 j + u)) ∧
          ‖state - free‖ ≤ (M₀ / O.movingConstant) * O.dBeta ∧
          ‖free‖ ≤ cDeg ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
            (Real.exp (2 * C.externalExponent) *
              (2 * Real.exp C.externalExponent * C.externalMass) ^ 2)) := by
  obtain ⟨b, rate, M₀, hb, hrate, hM₀, hdefect⟩ :=
    coefficientRgMovingSourceInitialDefectLpDegreeRate_uniform_of_externalInputs
      family hparity hexistence W F K hweight hsmall hcDeg hmargin hspatial
  obtain ⟨a, ρA, M, hρA, hM, hnorm⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K family hspatial
  refine ⟨b, rate, M₀, hb, hrate, hM₀, ?_⟩
  filter_upwards [hdefect, hnorm, eventually_ge_atTop (0 : ℝ)] with β hdefectβ hnormβ hβ₀
  intro D hβ i ξ hξ Q q hfast hmu hprofile T hT hscale L Mplane sites E Dsp κFlow ρFlow O κ ρ
    hβeq hr hκ hρ hρ₁ hs₁ hκs w bare e u weight
  have hs : 0 < infraredScale Dsp.shell 0 := div_pos Dsp.shell.dStar.property (by positivity)
  obtain ⟨defect, hcoord, hbound⟩ := hdefectβ hβ i ξ hξ Q q hfast hmu hprofile T hT hscale
    L Mplane sites E Dsp.shell.p (infraredScale Dsp.shell 0) κ ρ hs hs₁ hκ hρ hρ₁
    (hκs.trans (min_le_left _ _)) a ⟨1, zero_lt_one⟩ ρA hρA
    ((hnormβ hβ ξ hξ Q i q L Mplane sites).trans_lt hM)
  obtain ⟨free, hfree, hfreeNorm⟩ := movingFirstStepBareSingleEdge_memLp_of_radius
    D β ξ (K i) q L Mplane sites E Dsp.shell.p (ρ := ρ) hs hs₁ hκ
    (hκs.trans (min_le_right _ _))
  have he := congrArg Prod.fst E.toFirstSourceEdge_projects
  change blackVertex e.1 = E.val.1 at he
  have hu : -(firstTreePlanarOccurrence E.val.1).2 = u := by
    change -(firstTreePlanarOccurrence E.val.1).2 =
      -(firstTreePlanarOccurrence (blackVertex e.1)).2
    rw [he]
  have hfree' (k : SourceRGRawSourceIndex) : free k = weight k *
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare Dsp.shell.p)
        (2 * k.1 + 2) k.2.1 (fun j => k.2.2 j + u) := by
    rw [hfree k]
    simp only [torusFirstTrees_sourceRootedRawCoordinate, hu, weight, bare]
  obtain ⟨state, hstate, _, hnorm'⟩ :=
    coefficientRgInitialFlowState_of_endpointDefect O w e bare κ ρ
      (hβeq.symm ▸ hβ₀) hr hM₀.le hfree' hcoord (hβeq.symm ▸ hbound)
  refine ⟨free, state, hfree', hstate, hnorm', hfreeNorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ρ) hρ₁ 2) (by positivity)

end TiltedIsing.Impl.RG
