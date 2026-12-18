-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMember
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceGrowthUniform
import Mathlib.Tactic

/-! # Compact-uniform one-source conjunct for the sampled bulk table -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers

/-- The same-member inputs for the one-source trajectory. The ordinary
endpoint budget and all shell parameters are measured at the independent
source chart weight. The output maps and initial defect use one common
bound C before the choice of the marked edge. -/
@[expose] def HmsosSampledOneSourceMemberInputsAt
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ ρ C c₁ cΓ M : ℝ) (a b c : {x : ℝ // 0 < x}) (R : NNReal) : Prop :=
  firstBulkSourceMarkedNorm w a c R < ⊤ ∧
  (D.shell.dStar : ℝ) ≤ 1 ∧
  κ * Real.sqrt (infraredScale D.shell 0) ≤ b.val ∧
  2 * ρ * Real.sqrt (infraredScale D.shell 0) < c.val ∧
  (c₁ / cΓ) * (M * O.dBeta) < 1 / 2 ∧
  (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) ∧
  (∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi) ∧
  (∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
    O.initialInteraction j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (M * O.dBeta)) ∧
  (∀ j, Nonempty (HmsosSampledOneSourceShellOperators D O κ ρ C j)) ∧
  ∀ e : CoefficientRgEdge,
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let direction : CoefficientRgFiniteSource {e} := fun _ => 1
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let U₀ : SourceRGRawKernel := fun n α x => sourceRGRawOneSource
      (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ 0)
      direction n α (fun l => x l + u)
    Nonempty (HmsosSampledOneSourceInitialAt D κ ρ C O.dBeta U₀)

/-- Compact-uniform second conjunct of the sampled bulk source table.
The normalization rate and constants precede temperature, slope,
weight and edge. The first-step kernel is the moving kernel of the
selected member. The support-indexed Taylor radius belongs to the
other conjunct (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceGrowth_slice_uniform_of_memberInputs_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants}
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i))
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (MP : CoefficientRgMatchedFlowParameters)
    {κSource ρSource Cstep c₁ cΓ MSource η : ℝ}
    (hκ : 0 < κSource) (hρ : 0 < ρSource)
    (hdegree : 20 * Real.sqrt cΓ ≤ ρSource) (hM : 0 ≤ MSource)
    (a b c : {x : ℝ // 0 < x}) (Rₘ : NNReal) (hR : 0 < Rₘ)
    (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M R) :
    ∃ Kflow Cflow rflow : ℝ, Kflow = MP.C ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) (i : ι) (y : α i)
        (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ (K i).weights →
        let kernel := movingFirstStepBulkKernel Q (K i) L T sites y
        HmsosSampledOneSourceMemberInputsAt D O kernel κSource ρSource Cstep c₁ cΓ MSource a b c Rₘ →
        ∀ e : CoefficientRgEdge, ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) κSource ρSource Kflow Cflow rflow blocks state free := by
  obtain ⟨Kflow, Cflow, rflow, hK, hg⟩ :=
    hmsosSampledOneSourceGrowth_slice_uniform_of_sourceDegreeContractions_and_externalInputs
      (Cstep := Cstep) hexistence hparity K F MP hκ.le hρ h
  refine ⟨Kflow, Cflow, rflow, hK, ?_⟩
  filter_upwards [hg, MP.eventually_sourceNormalizationSmall] with β hg hnorm
  intro hβ ξ hξ Q i y L T sites D O hMember kernel hargs
  obtain ⟨hmarked, hscale, hspace, hinitial, hsmall, hShell, hcut, hV, hOps, hInit⟩ := hargs
  apply hg hβ ξ hξ Q i y L T sites D O hMember
  intro e
  have hcausal : O.FlowIsCausal := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ := hMember
    exact hc
  exact hmsosSampledOneSourceContractionsAt_of_markedNorm_seed_and_ordinaryBounds O hcausal
    hMember.hasCausalNormalization (hnorm hMember) kernel
    (fun S hS m => movingFirstStepBulkKernel_unbalanced Q (K i) L T sites y S hS m)
    a b c Rₘ hR hmarked hκ hρ hM hη hmargin hscale hspace hinitial hdegree hsmall hShell hcut hV hOps
    e (hInit e)

end TiltedIsing.Impl.RG
