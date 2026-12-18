-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStep
public import TiltedIsing.Impl.RG.JetKernelTreeRootIdentification

import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import Mathlib.Tactic

/-! # The untrimmed signed source-free root -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The untrimmed output contains the normalized carry once, together
with all signed contracted terms of its same input family. -/
@[expose] noncomputable def untrimmedRootTerms {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) {I : Type*} (K : I → JetKernel p) (ζ : ℂ) :
    I ⊕ JetKernelTreeContractedRootIndex G h I → JetKernel p :=
  Sum.elim (fun i => (K i).normalize ζ) (jetKernelTreeContractedRootTerm G h K ζ)

/-- Bound the sum of individual untrimmed rooted norms, then identify the
signed sum with the actual next kernel. The input bound is on the same
incoming family. The output estimate is obtained from the primitive
shell bounds and the actual rooted occurrence sums. -/
theorem untrimmedRootTerms_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    {κ b s c₁ cΓ : ℝ} (P : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hb : 0 < b) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, rootNorm (K i) κ b s) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let G := jetKernelCanonicalIntegration g
    let T := untrimmedRootTerms G h K ζ
    (∑' t, rootNorm (T t) κ b (s / 2)) ≤ ENNReal.ofReal
      ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * x) ∧
    JetKernel.tsum T = (G.integration h (JetKernel.tsum K)).normalize ζ := by
  dsimp only
  let G := jetKernelCanonicalIntegration g
  let B := jetKernelTreeContractedRootTerm G h K ζ
  let A := fun i => (K i).normalize ζ
  let a := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hA : (∑' i, (A i).normAt κ b (s / 2)) ≤ ENNReal.ofReal (4 * x) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal 4 * rootNorm (K i) κ b s := ENNReal.tsum_le_tsum
        (fun i => (K i).rawCarry_normAt_halve_le P.kappa_nonneg hb.le P.scale_pos ζ hζ)
      _ = ENNReal.ofReal 4 * ∑' i, rootNorm (K i) κ b s := ENNReal.tsum_mul_left
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_mul le_rfl hK bot_le bot_le
  have hB : (∑' t, (B t).normAt κ b (s / 2)) ≤ ENNReal.ofReal ((a + 2) * x) := by
    apply (ENNReal.tsum_le_tsum (fun t =>
      (B t).normAt_half_le_pretrimNorm κ b s P.kappa_nonneg P.scale_pos.le)).trans
    apply (jetKernelTreeContractedRootTerm_sum_pretrimNorm_le G h κ b s c₁ cΓ
      jetKernelOneStepSelfConstant (1 / 96) ζ (P.oneStepEstimate b _ ζ hb le_rfl)
      hζ hreserve K x hx hCs hK (div_nonneg P.line_pos.le P.gram_pos.le) hsmall).trans
    apply ENNReal.ofReal_le_ofReal
    change (a + 2 * (c₁ / cΓ) * x) * x ≤ (a + 2) * x
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hsmall)]
  constructor
  · change (∑' t, (Sum.elim A B t).normAt κ b (s / 2)) ≤ ENNReal.ofReal ((6 + a) * x)
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact (add_le_add hA hB).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * x) (by positivity : 0 ≤ (a + 2) * x)]
      congr 1
      ring)
  · have hAf := hA.trans_lt ENNReal.ofReal_lt_top
    have hBf := hB.trans_lt ENNReal.ofReal_lt_top
    have hsum := jetKernelTreeContractedRootTerm_tsum_eq g h κ b s c₁ cΓ (1 / 96) ζ
      P P.kappa_nonneg hb le_rfl hζ hreserve K x hx hK hsmall
    change JetKernel.tsum (Sum.elim A B) = (G.integration h (JetKernel.tsum K)).normalize ζ
    rw [jetKernelTree_tsum_sum A B
      (jetKernelTree_coefficient_summable_all A κ b (s / 2) hb (half_pos P.scale_pos) hAf)
      (jetKernelTree_coefficient_summable_all B κ b (s / 2) hb (half_pos P.scale_pos) hBf)]
    change (JetKernel.tsum A).add
      (JetKernel.tsum (jetKernelTreeContractedRootTerm (jetKernelCanonicalIntegration g) h K ζ)) = _
    rw [hsum]
    rw [← JetKernel.normalize_tsum K]
    unfold JetKernelIntegration.integration JetKernelIntegration.betaKernel
    rw [JetKernel.normalize_add, JetKernel.normalize_add]
    apply JetKernel.ext_value
    funext n α y
    exact (add_assoc _ _ _).symm

end TiltedIsing.Impl.RG.Packet3

