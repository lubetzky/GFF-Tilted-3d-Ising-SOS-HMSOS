-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgF54CutoffCaps
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import Mathlib.Tactic

/-! # Pass the matched first-step scale unchanged to the finite cutoff -/

public section

namespace TiltedIsing.Impl.RG

/-- If the first-step scale is below the common analytic cap and the
geometric and pressure caps, the two clips in the selector leave
it unchanged. The lower bound on the caps is chosen before the weight
and the exterior cost (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgF54Cutoff_exactRadius_of_commonCaps
    (W : CoefficientRgCompactLiquidWeightSet) {dFirst dOuter E : ℝ}
    (hFirst : 0 < dFirst) (hOuter : 0 < dOuter) (hE : 0 ≤ E) :
    ∃ cap > 0, ∀ w ∈ W.weights, ∀ (C : FirstStepFamilyConstants), C.scale ≤ cap →
      C.scale ≤ dFirst ∧ C.scale ≤ dOuter ∧
      C.scale ≤ torusFirstStepSourceCutoffRadius w ∧
      ∀ cost : ℝ, 0 ≤ cost → cost ≤ E →
        min (torusFirstStepSourceCutoffRadius w)
          (min C.scale ((freeDimerPressure w / (32 * (cost + 1))) ^ 2)) = C.scale := by
  obtain ⟨d, hd, hW⟩ := coefficientRgF54CutoffCaps_uniform_lowerBound W E hE
  refine ⟨min (min dFirst dOuter) d, lt_min (lt_min hFirst hOuter) hd, ?_⟩
  intro w hw C hC
  obtain ⟨hgeom, hpressure⟩ := hW w hw
  have hCds := hC.trans (min_le_left _ _)
  have hCd := hC.trans (min_le_right _ _)
  have hCgeom := hCd.trans hgeom
  refine ⟨hCds.trans (min_le_left _ _), hCds.trans (min_le_right _ _), hCgeom, ?_⟩
  intro cost hcost hcostE
  rw [min_eq_left (hCd.trans (hpressure cost hcost hcostE)), min_eq_right hCgeom]

/-- The geometric reserve constructs a torus cutoff at the specified
first-step scale. This is the profile used by the physical first-step
multiplier, with the external support at twice the same scale
(Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]). -/
theorem coefficientRgTorusFirstStepCutoff_exists_of_scale_le
    (w : LiquidHoneycombWeights) (C : FirstStepFamilyConstants)
    (hC : C.scale ≤ torusFirstStepSourceCutoffRadius w) :
    ∃ cut : TorusFirstStepCutoff, cut.cutoff.weights = w ∧
      cut.profile = firstParametersProfile ∧ cut.cutoff.d.val = C.scale := by
  have hangle : C.scale ≤ liquidRootAngle₁ w / 4 := by
    have hsmall : C.scale ≤ liquidRootAngle₁ w / 8 :=
      hC.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(liquidRootAngles_mem_Ioo w).1.1]
  have hbound : C.scale ≤ firstIntegrationBoundaryScale w / 4 :=
    hC.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb := firstIntegrationBoundaryScale_pos w
  let cut : TorusFirstStepCutoff :=
    ⟨firstParametersCutoff w C.scale C.scale_pos hangle, firstParametersProfile,
      firstParametersCutoff_usesProfile w C.scale C.scale_pos hangle,
      by change C.scale < firstIntegrationBoundaryScale w; linarith,
      by change 2 * C.scale < firstIntegrationBoundaryScale w; linarith, C.scale_le_half⟩
  exact ⟨cut, rfl, rfl, rfl⟩

/-- A cutoff at the first-step record's own scale has the exact exterior
multiplier in the sampled member's tie. The compensating interaction and
the record stay fixed when the finite cutoff is attached (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.TiedToMatchedMemberAt.exists_torusCutoff_of_scale_le
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {a c r : {x : ℝ // 0 < x}}
    {C : FirstStepFamilyConstants} {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    (h : O.TiedToMatchedMemberAt F β hβ ξ hξ w s b a c r C K)
    (hC : C.scale ≤ torusFirstStepSourceCutoffRadius w) :
    ∃ cut : TorusFirstStepCutoff, cut.cutoff.weights = w ∧
      cut.profile = firstParametersProfile ∧ cut.cutoff.d.val = C.scale ∧
      ∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal
        cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k := by
  obtain ⟨cut, hw, hprof, hs⟩ := coefficientRgTorusFirstStepCutoff_exists_of_scale_le w C hC
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hext, _⟩ := h
  refine ⟨cut, hw, hprof, hs, fun y k => ?_⟩
  rw [hw, hprof, hs, hext]

end TiltedIsing.Impl.RG
