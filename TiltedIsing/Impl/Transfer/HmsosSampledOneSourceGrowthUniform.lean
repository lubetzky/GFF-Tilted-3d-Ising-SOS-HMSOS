-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceGrowth
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCarry
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Tactic

/-! # Uniform one-source assembly on the moving first-step family -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped Topology

/-- Enlarge the common size bound for the contraction projections and
bare state, keeping the same operators and physical representatives. -/
private def HmsosSampledOneSourceContractionsAt.raiseBound
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    {F : Finset CoefficientRgEdge} {δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel}
    {a : CoefficientRgFiniteSource F} {κ ρ C B : ℝ} (hCB : C ≤ B) (hd : 0 ≤ O.dBeta)
    (A : HmsosSampledOneSourceContractionsAt D O δ₀ a κ ρ C) :
    HmsosSampledOneSourceContractionsAt D O δ₀ a κ ρ B :=
  { A with
    bare_bound := A.bare_bound.trans hCB
    initial_difference := A.initial_difference.trans (mul_le_mul_of_nonneg_right hCB hd)
    self_bound := fun j => ⟨(A.self_bound j).1.trans hCB, (A.self_bound j).2⟩
    branch_bound := fun j => ⟨(A.branch_bound j).1.trans (mul_le_mul_of_nonneg_right hCB hd),
      (A.branch_bound j).2.trans (mul_le_mul_of_nonneg_right hCB hd)⟩ }

/-- Compact-uniform conditional assembly of the one-source conjunct of
the sampled bulk bounds. Use the chart and production output selected by
the caller, with the moving first-step kernel from its tie. The initial
readout and the normalization and branching smallness thresholds hold
on the whole moving family. The spatial and degree weights of the source
chart are fixed independently of the history-certification weights. All
three conclusion constants precede temperature, slope, weight and marked
edge (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceGrowth_slice_uniform_of_sourceDegreeContractions_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants}
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i))
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (MP : CoefficientRgMatchedFlowParameters)
    {κSource ρSource : ℝ} (hκ : 0 ≤ κSource) (hρ : 0 < ρSource)
    {P₀ d G E a₀ M R Cstep : ℝ}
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
        (∀ e : CoefficientRgEdge, Nonempty (HmsosSampledOneSourceContractionsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) κSource ρSource Cstep)) →
        ∀ e : CoefficientRgEdge, ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) κSource ρSource Kflow Cflow rflow blocks state free := by
  obtain ⟨B₀, hB₀, hread⟩ :=
    coefficientRgPhysicalSourceInitialReadout_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  obtain ⟨a₀UV, rUV, BUV, hrUV, hBUV, huv⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  let B := max B₀ Cstep
  have hB : 1 ≤ B := hB₀.trans (le_max_left _ _)
  let decay (β : ℝ) := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
  have hp : Tendsto (fun β : ℝ => Real.rpow β (2 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hd : Tendsto decay atTop (𝓝 0) := by
    simpa only [decay, Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos MP.cd_pos))).const_mul MP.Cd
  have hb : Tendsto (fun β => B * decay β) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul B
  refine ⟨MP.C, B + B ^ 2, 19 / 32, rfl, ?_⟩
  filter_upwards [hread, huv, MP.eventually_sourceNormalizationSmall,
    hd.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hb.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 128)] with β hread huv hnormSmall hdβ hbβ
  intro hβ ξ hξ Q i y L T sites D O hMember kernel hA e
  have heq : O.dBeta = decay β := by
    obtain ⟨hOβ, _, hCd, hcd, _⟩ := hMember
    rw [O.dBeta_eq, hOβ, hCd, hcd]
  have hcausal : O.FlowIsCausal := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ := hMember
    exact hc
  obtain ⟨A⟩ := hA e
  exact hmsosSampledOneSourceGrowth_of_contractions D O
    (coefficientRgFirstStepSourceField kernel D.shell.p) (fun _ => 1)
    hcausal hMember.hasCausalNormalization (heq.symm ▸ hdβ)
    (hnormSmall hMember) hκ hρ hB (heq.symm ▸ hbβ)
    ((hread hβ ξ hξ Q i y L T sites D MP.κ MP.ρ O e).trans (le_max_left _ _))
    (coefficientRgPhysicalSource_differentiable_zeroScale_of_markedNorm D O.normalizedShells
      O.prescribedHistory O.initialInteraction kernel a₀UV ⟨1, zero_lt_one⟩ rUV hrUV
      ((huv hβ ξ hξ Q i y L T sites).trans_lt hBUV) (fun _ => 1))
    (A.raiseBound (le_max_right _ _) (heq.symm ▸ (show 0 ≤ decay β by
      positivity [MP.Cd_pos])))

/-- Compact-uniform conditional assembly of the one-source conjunct of
the sampled bulk bounds. Use the chart and production output selected by
the caller, with the moving first-step kernel from its tie. The initial
readout and the normalization and branching smallness thresholds hold
on the whole moving family. All three conclusion constants precede
temperature, slope, weight and marked edge (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceGrowth_slice_uniform_of_contractions_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants}
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i))
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (MP : CoefficientRgMatchedFlowParameters)
    (hκ : 0 ≤ MP.κ) (hρ : 0 < MP.ρ)
    {P₀ d G E a₀ M R Cstep : ℝ}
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
        (∀ e : CoefficientRgEdge, Nonempty (HmsosSampledOneSourceContractionsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) MP.κ MP.ρ Cstep)) →
        ∀ e : CoefficientRgEdge, ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) MP.κ MP.ρ Kflow Cflow rflow blocks state free :=
  hmsosSampledOneSourceGrowth_slice_uniform_of_sourceDegreeContractions_and_externalInputs
    hexistence hparity K F MP hκ hρ h

end TiltedIsing.Impl.RG
