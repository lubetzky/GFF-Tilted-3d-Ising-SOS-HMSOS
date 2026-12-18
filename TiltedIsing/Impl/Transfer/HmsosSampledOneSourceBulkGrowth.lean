-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMemberUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOperatorUniform
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCarry
import Mathlib.Tactic

/-! # The one-source bulk growth conjunct from the uniform shell bounds -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped Topology

/-- The analytic inputs on the moving first-step member. The shell and
ordinary bounds and the UV defect are all tested at the same independent
source chart weight. The norm constant of the bare state and UV defect
is specified before the edge and member. -/
@[expose] def HmsosSampledOneSourceBulkGrowthInputsAt
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ ρ Cseed M J L c₁ cΓ C A : ℝ)
    (a b c : {x : ℝ // 0 < x}) (R : NNReal) : Prop :=
  ‖D.A.toContinuousLinearMap‖ ≤ M ∧
  ‖D.A.symm.toContinuousLinearMap‖ ≤ J ∧
  (D.shell.dStar : ℝ) ≤ 1 ∧
  κ * Real.sqrt (infraredScale D.shell 0) ≤ b.val ∧
  2 * ρ * Real.sqrt (infraredScale D.shell 0) < c.val ∧
  firstBulkSourceMarkedNorm w a c R < ⊤ ∧
  (∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi ∧
    SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) ∧
    Nonempty (HmsosSampledCenteredSourceShell D j (sourceRGPairing D O.normalizedShells j) κ c₁ cΓ C L)) ∧
  (∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
    O.initialInteraction j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (A * O.dBeta)) ∧
  ∀ e : CoefficientRgEdge,
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let direction : CoefficientRgFiniteSource {e} := fun _ => 1
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let U₀ : SourceRGRawKernel := fun n α x => sourceRGRawOneSource
      (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ 0)
      direction n α (fun l => x l + u)
    Nonempty (HmsosSampledOneSourceInitialAt D κ ρ Cseed O.dBeta U₀)

set_option backward.isDefEq.respectTransparency false in
/-- The one-source conjunct of the sampled bulk source table at the
independently chosen source weight. The fixed shell constants and initial
seed bound determine the flow constants before temperature, slope, weight
or marked edge. The Taylor radius is quantified separately in the first
conjunct (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceBulkGrowth_slice_uniform_degree_before_endpointBound
    {M J L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 1 ≤ L) :
    ∃ κ₀ > 0, ∀ {κSource : ℝ}, 0 < κSource → κSource ≤ κ₀ →
    ∀ {c₁ cΓ Cmem : ℝ}, 0 < cΓ →
    ∃ ρ₀ > 0, ∀ ρSource ≥ ρ₀, ∀ {A : ℝ}, 0 ≤ A →
    ∀ [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
      {C : ι → FirstStepFamilyConstants}
      (_hexistence : FreeLiquidLawExistenceInput) (_hparity : HoneycombTorusParitySignInput)
      (K : ∀ i, FirstStepFamilyData (α i) (C i))
      (F : TemperatureIndexedFamily (ℝ × ℝ)) (MP : CoefficientRgMatchedFlowParameters)
      {P₀ d G E a₀ M₀ R : ℝ}
      (_h : CoefficientRgFirstStepSpatialUniformInputs C
        (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M₀ R),
    ∀ (Cseed : ℝ)
      (a b c : {x : ℝ // 0 < x}) (Rₘ : NNReal), 0 < Rₘ →
    ∀ η > 0, b.val + η ≤ a.val →
    ∃ Kflow Cflow rflow : ℝ, Kflow = MP.C ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) (i : ι) (y : α i)
        (ℓ : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ (K i).weights →
        let kernel := movingFirstStepBulkKernel Q (K i) ℓ T sites y
        HmsosSampledOneSourceBulkGrowthInputsAt D O kernel
          κSource ρSource Cseed M J L c₁ cΓ Cmem A a b c Rₘ →
        ∀ e : CoefficientRgEdge, ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) κSource ρSource Kflow Cflow rflow blocks state free := by
  obtain ⟨κ₀, hκ₀, hchoose⟩ := hmsosSampledOneSourceShellOperators_uniform_degree_before_endpointBound hM hJ hL
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κSource hκ hκcap c₁ cΓ Cmem hΓ
  obtain ⟨ρ₀, hρ₀, hOps⟩ := hchoose hκ hκcap (c₁ := c₁) (C := Cmem) hΓ.le
  refine ⟨max ρ₀ (20 * Real.sqrt cΓ), hρ₀.trans_le (le_max_left _ _), ?_⟩
  intro ρSource hρ A hA order ι α C hexistence hparity K F MP P₀ d G E a₀ M₀ R h Cseed a b c Rₘ hR η hη hmargin
  have hρ' : ρ₀ ≤ ρSource := (le_max_left _ _).trans hρ
  have hdeg : 20 * Real.sqrt cΓ ≤ ρSource := (le_max_right _ _).trans hρ
  obtain ⟨Cstep, _, hOps⟩ := hOps ρSource hρ' hA
  let B := max Cseed Cstep
  obtain ⟨Kflow, Cflow, rflow, hK, hgrow⟩ :=
    hmsosSampledOneSourceGrowth_slice_uniform_of_memberInputs_and_externalInputs
      (Cstep := B) (c₁ := c₁) hexistence hparity K F MP hκ (hρ₀.trans_le hρ') hdeg hA
      a b c Rₘ hR hη hmargin h
  let decay (β : ℝ) := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
  have hp : Tendsto (fun β : ℝ => Real.rpow β (2 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hd : Tendsto decay atTop (𝓝 0) := by
    simpa only [decay, Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos MP.cd_pos))).const_mul MP.Cd
  have hsmall := ((hd.const_mul A).const_mul (max Cmem c₁ / cΓ)).eventually_lt_const
    (by simp : max Cmem c₁ / cΓ * (A * 0) < 1 / 2)
  refine ⟨Kflow, Cflow, rflow, hK, ?_⟩
  filter_upwards [hgrow, MP.eventually_sourceNormalizationSmall, hsmall] with β hg hnormSmall hsmall
  intro hβ ξ hξ Q i y ℓ T sites D O hMember kernel hInputs
  obtain ⟨hDM, hDJ, hs, hspace, hinitial, hmarked, hShell, hV, hSeed⟩ := hInputs
  have heq : O.dBeta = decay β := by
    obtain ⟨hβO, _, hCd, hcd, _⟩ := hMember
    rw [O.dBeta_eq, hβO, hCd, hcd]
  have hsmall' : (max Cmem c₁ / cΓ) * (A * O.dBeta) < 1 / 2 := heq.symm ▸ hsmall
  have hd₀ : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
  have hsmall₁ : (c₁ / cΓ) * (A * O.dBeta) < 1 / 2 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hΓ.le)
      (mul_nonneg hA hd₀)).trans_lt hsmall'
  have hcausal : O.FlowIsCausal := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ := hMember
    exact hc
  have hVbound (j : ℕ) :
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt κSource ρSource (infraredScale D.shell j) ∧
        (V.normAt κSource ρSource (infraredScale D.shell j)).toReal ≤ A * O.dBeta :=
    ⟨(hV j).trans_lt ENNReal.ofReal_lt_top,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV j)).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hA hd₀))⟩
  apply hg hβ ξ hξ Q i y ℓ T sites D O hMember
  refine ⟨hmarked, hs, hspace, hinitial, hsmall₁, fun j => (hShell j).2.1, fun j => (hShell j).1,
    hV, fun j => ?_, fun e => ?_⟩
  · obtain ⟨S⟩ := hOps D hDM hDJ hs O hcausal hMember.hasCausalNormalization (hnormSmall hMember)
      hsmall'.le (fun j => (hShell j).2.1) (fun j => Classical.choice (hShell j).2.2) hVbound j
    exact ⟨{ S with
      self_norm := ⟨S.self_norm.1.trans (le_max_right _ _), S.self_norm.2⟩
      branch_norm := ⟨S.branch_norm.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd₀),
        S.branch_norm.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd₀)⟩ }⟩
  · obtain ⟨I⟩ := hSeed e
    exact ⟨{ I with
      bare_bound := I.bare_bound.trans (le_max_left _ _)
      defect := I.defect.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₀) }⟩

/-- The one-source conjunct from analytic inputs on the moving first-step
member, with the ordinary endpoint constant specified before the degree
threshold (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceBulkGrowth_slice_uniform_of_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants}
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i))
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (MP : CoefficientRgMatchedFlowParameters)
    {M J L P₀ d G E a₀ M₀ R : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 1 ≤ L)
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M₀ R) :
    ∃ κ₀ > 0, ∀ {κSource : ℝ}, 0 < κSource → κSource ≤ κ₀ →
    ∀ {c₁ cΓ Cmem A : ℝ}, 0 < cΓ → 0 ≤ A →
    ∃ ρ₀ > 0, ∀ ρSource ≥ ρ₀, ∀ (Cseed : ℝ)
      (a b c : {x : ℝ // 0 < x}) (Rₘ : NNReal), 0 < Rₘ →
    ∀ η > 0, b.val + η ≤ a.val →
    ∃ Kflow Cflow rflow : ℝ, Kflow = MP.C ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) (i : ι) (y : α i)
        (ℓ : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ (K i).weights →
        let kernel := movingFirstStepBulkKernel Q (K i) ℓ T sites y
        HmsosSampledOneSourceBulkGrowthInputsAt D O kernel
          κSource ρSource Cseed M J L c₁ cΓ Cmem A a b c Rₘ →
        ∀ e : CoefficientRgEdge, ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) κSource ρSource Kflow Cflow rflow blocks state free := by
  obtain ⟨κ₀, hκ₀, hchoose⟩ :=
    hmsosSampledOneSourceBulkGrowth_slice_uniform_degree_before_endpointBound hM hJ hL
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κSource hκ hκcap c₁ cΓ Cmem A hΓ hA
  obtain ⟨ρ₀, hρ₀, hGrowth⟩ := hchoose hκ hκcap (c₁ := c₁) (Cmem := Cmem) hΓ
  exact ⟨ρ₀, hρ₀, fun ρ hρ => hGrowth ρ hρ hA hexistence hparity K F MP h⟩

end TiltedIsing.Impl.RG
