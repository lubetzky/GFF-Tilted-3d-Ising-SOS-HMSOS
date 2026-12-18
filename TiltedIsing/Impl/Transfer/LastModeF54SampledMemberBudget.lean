-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledInputBudget
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberTrim
import TiltedIsing.Impl.RG.CriticalFlowBallAdmissibility
import Mathlib.Tactic

/-! # The sampled input budget at the shared matched-flow constants -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- Extract the normalization and two input estimates from the sampled
history at the common matched-flow constants. Both trims refer to its
actual compensated initial interaction (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledMemberInputBudget_of_jetBound
    (MP : CoefficientRgMatchedFlowParameters) (C Cvac : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (β : ℝ) (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (Hflow : SourceCriticalHistory) (quarticLimit : ℝ)
    (hδ₁ : coefficientRgMovingScale MP.Cd MP.cd β ≤ 1)
    (hε : 2 * max 1 MP.C * coefficientRgMovingScale MP.Cd MP.cd β ≤ min C.ε₀ Cvac.ε₀)
    (hscalar : MP.C * (coefficientRgMovingScale MP.Cd MP.cd β) ^ 2 < 1)
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (Hflow.q j) +
      |Hflow.lambda (j + 1) - Hflow.lambda j| + |Hflow.lambda j - quarticLimit| ≤
        MP.C * coefficientRgMovingScale MP.Cd MP.cd β * (((2 : ℝ) ^ (-MP.rDecay)) ^ j))
    (hlim : |quarticLimit| ≤ MP.C * coefficientRgMovingScale MP.Cd MP.cd β)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1) :
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let B := max 1 MP.C
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory Hflow ζ)
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let s := infraredScale D.shell
    let K (C : JetFlowConstants) :=
      3 * C.cS + C.C₁ * (C.CLoc * (2 * B)) ^ 2 + C.CLoc * (2 * B)
    (∀ j, |R.z (j + 1)| ≤ MP.C * δ ^ 2) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
    (∀ j, SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j)) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      C.κ C.ρ (s 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      Cvac.κ Cvac.ρ (s 0) ≤ ENNReal.ofReal (3 * Cvac.cS * δ) →
    (∀ j, 0 < R.Z j) ∧
    (∀ j, |R.z (j + 1)| ≤ MP.C * δ ^ 2) ∧
    (∀ J, JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
      D.shell A V J (2 * B * δ) δ) ∧
    ∀ j,
      (G.flowInput D.shell A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (K C * δ) ∧
      (G.flowInput D.shell A V j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (s j) ≤ ENNReal.ofReal (K Cvac * δ) := by
  intro δ B R ζ Dh g A G s K hz hshell hshellVac htrim htrimVac
  have hδ : 0 ≤ δ := by
    dsimp only [δ, coefficientRgMovingScale]
    exact (mul_pos MP.Cd_pos (Real.exp_pos _)).le
  obtain ⟨hZ, _, hratio⟩ := criticalReferenceNormalization_ratio_of_jet_bound R hscalar hz
  have hB : MP.C ≤ B := le_max_right _ _
  have hflow' j := (hflow j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB hδ) (by positivity :
      0 ≤ ((2 : ℝ) ^ (-MP.rDecay)) ^ j))
  have hlim' := hlim.trans (mul_le_mul_of_nonneg_right hB hδ)
  have hratio' j := (hratio j).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  obtain ⟨hbudget, hinput⟩ :=
    lastMode_sampledF54InputBudget_of_uniformHistory C Cvac hcalc hcalcVac hκ hρ
      B MP.rDecay (le_max_left _ _) MP.rDecay_pos.le D V Hflow quarticLimit δ hδ hδ₁
      hε hflow' hlim' Γ phase hphase hZ hratio' hshell hshellVac htrim htrimVac
  exact ⟨hZ, hz, hbudget, hinput⟩

end TiltedIsing.Impl.Transfer
