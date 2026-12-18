-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialDefect
public import TiltedIsing.Impl.RG.CoefficientRgUniformInitialDegreeDefect
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
import Mathlib.Tactic

/-! # Uniform initial conditions at the independent source weight -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped ENNReal

/-- The planar edge index for the physical singleton source, preserving its
black endpoint and orientation. -/
@[expose] def hmsosSampledPlanarSourceEdge (e : CoefficientRgEdge) :
    TorusFirstTreesPlanarSourceEdge :=
  ⟨torusFirstStepSourceEdge e, (honeycomb_adj_black_iff e.1 _).2 ⟨e.2, rfl⟩, rfl⟩

/-- The rooted planar edge gives back the physical singleton source label. -/
theorem hmsosSampledPlanarSourceEdge_label (e : CoefficientRgEdge) :
    (hmsosSampledPlanarSourceEdge e).toFirstSourceEdge = e :=
  torusFirstStepSourceEdge_injective (hmsosSampledPlanarSourceEdge e).toFirstSourceEdge_projects

/-- Take both initial states from the same moving first-step kernel on
the sampled member. The spatial and degree reserves are measured at the
independent source weight. The defect rate is chosen before the member
and edge, and its constant on a matched family is `B / MP.Cd`.
The bare state is quadratic with a bound independent of the edge
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceCenteredInitialStates_uniform_of_externalInputs
    [LinearOrder FieldOccurrence]
    (family : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights, FirstStepFamilyData
      (DressedSourceParameter (F i).s₀.val (F i).bStar) C)
    (hweight : ∀ i, (K i).weights = i.val)
    (hsmall : ∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights)
    {cDeg P₀ E a₀ : ℝ} (hcDeg : 0 < cDeg)
    (hmargin : cDeg * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32)
    (hspatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
      (fun i => freeDimerPressure (K i).weights) 1 P₀ C.scale C.ordinaryMass E
      a₀ C.externalMass C.rowMass) :
    ∃ b rate B : ℝ, 0 < b ∧ 0 < rate ∧ 0 < B ∧
      ∀ (MP : CoefficientRgMatchedFlowParameters), MP.cd ≤ rate →
      ∀ (κSource ρSource : ℝ), 0 ≤ κSource → 0 ≤ ρSource → 2 * ρSource ≤ cDeg →
      ∀ᶠ β : ℝ in atTop, let S := family.slice β
      ∀ (hβ : β ∈ S.betaRange) (i : W.weights) (ξ : ℝ × ℝ) (hξ : ξ ∈ S.parameterRange)
        (Q : RGCoefficientSplitCertificate S β hβ ξ hξ)
        (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2 * C.scale) k) →
      ∀ (T : ℕ → RGTorusShape), (∀ n, T n ∈ S.tori) →
        Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData)
        (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP S β hβ ξ hξ (K i).weights →
        let s := infraredScale D.shell 0
        s ≤ 1 → κSource * Real.sqrt s ≤ min b (C.externalExponent / 4) →
      ∀ e : CoefficientRgEdge,
        let w := movingFirstStepBulkKernel Q (K i) L M sites q
        let bare := movingFirstStepCenteredBareSource S β ξ (K i) q L M sites
          (hmsosSampledPlanarSourceEdge e) D.shell.p
        let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
        let weight (l : SourceRGRawSourceIndex) :=
          (sourceRGRawAnchoredRemainderWeight 0 κSource ρSource s l : ℂ)
        ∃ state free : SourceRGRawSourceSpace,
          (∀ l, free l = weight l * bare (2 * l.1 + 2) l.2.1 l.2.2) ∧
          ‖free‖ ≤ (2 * ρSource) ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
            (Real.exp (2 * C.externalExponent) *
              (2 * Real.exp C.externalExponent * C.externalMass) ^ 2)) ∧
          (∀ l, state l = weight l *
            sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference D O.normalizedShells
              O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
              (fun _ => 1) (2 * l.1 + 2) l.2.1 (fun j => l.2.2 j + u)) ∧
          ‖state - free‖ ≤ (B / MP.Cd) * O.dBeta := by
  obtain ⟨b, rate, B, hb, hrate, hB, hdefect⟩ :=
    coefficientRgMovingSourceRootedRawDegreeRate_uniform_of_externalInputs family hparity
      hexistence W F K hweight hsmall hcDeg hmargin hspatial
  obtain ⟨a, ρA, A, hρA, hA, hnorm⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K family hspatial
  refine ⟨b, rate, B, hb, hrate, hB, ?_⟩
  intro MP hMP κSource ρSource hκ hρ hdeg
  filter_upwards [hdefect, hnorm] with β hdefect hnorm
  intro S hβ i ξ hξ Q q hfast hmu hprofile T hT hsize L M sites D O hMember
    s hs hreserve e w bare u weight
  obtain ⟨hβeq, _, hCd, hcd, _⟩ := hMember
  have hs₀ : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let ePlanar := hmsosSampledPlanarSourceEdge e
  have he : ePlanar.toFirstSourceEdge = e := hmsosSampledPlanarSourceEdge_label e
  obtain ⟨state, free, hfree, hfreeBound, hstate, hdiff⟩ :=
    hmsosSampledOneSourceCenteredInitialStates_of_rootedMass Q (K i) q L M sites ePlanar O
      hβeq (hcd.trans_le hMP) hB.le hs hκ hρ (hreserve.trans (min_le_right _ _))
      a ⟨1, zero_lt_one⟩ ρA hρA ((hnorm hβ ξ hξ Q i q L M sites).trans_lt hA)
      (hdefect hβ i ξ hξ Q q hfast hmu hprofile T hT hsize L M sites ePlanar D.shell.p
        s κSource ρSource hs₀ hs hκ hρ hdeg (hreserve.trans (min_le_left _ _)))
  refine ⟨state, free, hfree, hfreeBound, ?_, hCd ▸ hdiff⟩
  let P (f : CoefficientRgEdge) := ∀ l : SourceRGRawSourceIndex, state l = weight l *
    sourceRGRawOneSource (F := {f}) (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
      (fun _ => 1) (2 * l.1 + 2) l.2.1
      (fun j => l.2.2 j + -(firstTreePlanarOccurrence (blackVertex f.1)).2)
  exact he ▸ (show P ePlanar.toFirstSourceEdge from hstate)

end TiltedIsing.Impl.RG
