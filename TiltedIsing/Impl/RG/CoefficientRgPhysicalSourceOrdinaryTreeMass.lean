-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryRepresentative
public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import TiltedIsing.Impl.RG.JetKernelSeries
import Mathlib.Tactic

/-! # Ordinary endpoint mass from the signed tree expansion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Inputs on the physical ordinary remainder at a fixed scale. The signed
representatives use the same action class and spatial and degree weights as
the marked step (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
structure CoefficientRgOrdinaryTreeMassInputsAt
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (κ ρ : ℝ) (j : ℕ) (mass : ℝ) : Prop where
  remainderRows :
    let R := @JetKernel.trim (jetF54SamplingKernel D) _
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j) D.shell j
    ∀ n a, Summable (fun x : RGAnchoredPositionTuple n => ‖R.value (n + 1) a x.val‖)
  signedTrees :
    let s := infraredScale D.shell j
    let R := @JetKernel.trim (jetF54SamplingKernel D) _
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j) D.shell j
    ∃ J : JetKernelTreePositiveIndex (sourceRGIntegration D O.normalizedShells) Unit j →
        JetKernel D.shell.p,
      Quotient.mk (sourceRGActionSetoid D j) (JetKernel.tsum J) =
        Quotient.mk (sourceRGActionSetoid D j) R ∧
      (∑' t, (J t).normAt κ ρ s) ≤ ENNReal.ofReal mass

/-- The irrelevant tree majorant is linear in the initial mass and
quadratic in the local endpoint budget. With both of order (d), it is
uniformly of order (d) for (d ≤ 1), at every scale (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgOrdinaryTreeMass_le_of_decay
    (C : JetFlowConstants) {d δ ε A B : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hδ : 0 ≤ δ) (hδd : δ ≤ A * d)
    (hε : 0 ≤ ε) (hεd : ε ≤ B * d) (j : ℕ) :
    jetFlowDecay ^ j * (3 * C.cS * δ) + C.C₁ * (C.CLoc * ε) ^ 2 ≤
      (3 * C.cS * A + C.C₁ * (C.CLoc * B) ^ 2) * d := by
  have hq : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hj : jetFlowDecay ^ j ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg (by norm_num) _) hq.le
  have hcS := C.cS_pos
  have hfirst := (mul_le_of_le_one_left (by positivity : 0 ≤ 3 * C.cS * δ) hj).trans
    (mul_le_mul_of_nonneg_left hδd (by positivity : 0 ≤ 3 * C.cS))
  have hloc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hC₁ : 0 ≤ C.C₁ := by
    have hden := sub_pos.mpr hq
    have hm := C.mom₁_pos
    have hcR : 0 ≤ C.cR := by
      unfold JetFlowConstants.cR
      exact mul_nonneg (by positivity) (hm.le.trans (le_max_left _ _))
    unfold JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos]
  have he := mul_le_mul_of_nonneg_left hεd hloc
  have hsq : (C.CLoc * ε) ^ 2 ≤ (C.CLoc * (B * d)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hloc hε) he _
  have hd₂ : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  calc
    _ ≤ 3 * C.cS * (A * d) + C.C₁ * (C.CLoc * (B * d)) ^ 2 :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hsq hC₁)
    _ = 3 * C.cS * (A * d) + (C.C₁ * (C.CLoc * B) ^ 2) * d ^ 2 := by ring
    _ ≤ 3 * C.cS * (A * d) + (C.C₁ * (C.CLoc * B) ^ 2) * d :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hd₂
        (mul_nonneg hC₁ (sq_nonneg _)))
    _ = _ := by ring

/-- The norm sum of the signed tree representatives bounds the class
norm of the actual ordinary remainder. The local part can then be added
with the already established causal local-jet bound (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceOrdinaryRepresentative_of_treeMass
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C r : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hf : O.FlowIsCausal) (h : O.UniformBounds C r) (hr : 0 < r)
    {κ ρ B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hB : 0 ≤ B) (j : ℕ)
    (hTree : CoefficientRgOrdinaryTreeMassInputsAt O κ ρ j (B * O.dBeta)) :
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    ∃ W : JetKernel D.shell.p,
      (sourceRGActionSetoid D j).r W V ∧ W.FiniteAt κ ρ s ∧
      (W.normAt κ ρ s).toReal ≤ ((6 * ρ ^ 2 + ρ ^ 4) * (2 * C) + (B + 1)) * O.dBeta := by
  obtain ⟨J, hJ, hmass⟩ := hTree.signedTrees
  apply O.sourceOrdinaryRepresentative_of_remainderRootSize hf h hr hκ hρ hB j
    hTree.remainderRows
  rw [← hJ]
  exact (sourceRGAction_rootSize_le_representative D j κ ρ (JetKernel.tsum J)).trans
    ((JetKernel.tsum_normAt_le J κ ρ _).trans hmass)

/-! ## Statement

The first input fixes the original remainder's absolute rows. The second
supplies a signed tree sum with the same slow action and a bound on its
norm mass. The scalar estimate converts the ordinary initial and local
budgets into one scale-independent coefficient of the physical small
parameter. The conclusion is a representative of the actual ordinary
input in the marked-step chart. The tree identification and mass estimate
for the matched history are separate from this assembly.
-/

end TiltedIsing.Impl.RG
