-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentHighFields
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentHighFields
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-! # One-step high-field recurrence at a prepared parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem chartHigherDegree_add {p : Fin 2 → ℝ × ℝ} (A B : JetKernel p) :
    chartHigherDegree (A.add B) = (chartHigherDegree A).add (chartHigherDegree B) := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n <;> simp [JetKernel.add, chartHigherDegree, hn]

private theorem chartHigherDegree_normalize {p : Fin 2 → ℝ × ℝ} (A : JetKernel p) (ζ : ℂ) :
    chartHigherDegree (A.normalize ζ) = (chartHigherDegree A).normalize ζ := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n <;> simp [JetKernel.normalize, chartHigherDegree, hn]

private theorem chartHigherDegree_self {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (V : JetKernel p) :
    chartHigherDegree ((jetKernelCanonicalIntegration g).selfPart j V) =
      chartHigherDegree ((jetKernelCanonicalIntegration g).selfPart j (chartHigherDegree V)) := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · have hh : chartHigherDegree V = chartHigherDegree (chartHigherDegree V) := by
      apply JetKernel.ext_value
      funext n a x
      by_cases hn : 4 < n <;> simp [chartHigherDegree, hn]
    have hv := chartSelfPart_value_eq_of_high_agree g j V (chartHigherDegree V) hh n hn.le
    simpa only [chartHigherDegree, ite_eq_left hn] using congrFun (congrFun hv a) x
  · simp only [chartHigherDegree, ite_eq_right hn]

private theorem chartHigherDegree_integration_normalize {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (V : JetKernel p) (ζ : ℂ) :
    let G := jetKernelCanonicalIntegration g
    chartHigherDegree ((G.integration j V).normalize ζ) =
      (((chartHigherDegree V).normalize ζ).add
        (chartHigherDegree ((G.selfPart j (chartHigherDegree V)).normalize ζ))).add
          (chartHigherDegree ((G.branchingPart j V).normalize ζ)) := by
  intro G
  rw [JetKernelIntegration.integration, JetKernel.normalize_add, JetKernel.normalize_add,
    chartHigherDegree_add, chartHigherDegree_add, chartHigherDegree_normalize V]
  have hh :
      chartHigherDegree ((G.selfPart j V).normalize ζ) =
        chartHigherDegree ((G.selfPart j (chartHigherDegree V)).normalize ζ) := by
    rw [chartHigherDegree_normalize, chartHigherDegree_normalize]
    exact congrArg (fun K : JetKernel p => K.normalize ζ) (chartHigherDegree_self g j V)
  rw [hh]

private theorem add_add_normAt_le {p : Fin 2 → ℝ × ℝ}
    (A U W : JetKernel p) (κ b t : ℝ) (ht : 0 ≤ t) :
    ((A.add U).add W).normAt κ b t ≤ A.normAt κ b t + U.normAt κ b t + W.normAt κ b t := by
  calc
    _ ≤ (A.add U).normAt κ b t + W.normAt κ b t := (A.add U).add_normAt_le W κ b t ht
    _ ≤ _ := add_le_add (A.add_normAt_le U κ b t ht) le_rfl

/-- The actual high-field output is fed by the inherited high-field part
through the carry and unary terms, and by a quadratic source through
branching terms. The normalization can be prescribed at the receiving
shell. The constants use a single shell control and a fixed degree weight. -/
theorem preparedParentStep_higherDegree_normAt_le_of_shellControl
    (D : KernelChart) {j : ℕ} (h : Hist j) (V : JetKernel D.p)
    {κ b s c₁ cΓ x : ℝ} (S : JetKernelTreeShellControl (D.pair h) κ s c₁ cΓ)
    (hb : 0 < b) (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hV : (D.input h V).normAt κ b s ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (chartHigherDegree ((D.step h V).normalize ζ)).normAt κ b (s / 2) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) +
        ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2)) *
          (chartHigherDegree (D.input h V)).normAt κ b s +
      ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  let g := fun _ : ℕ => D.pair h
  let G := jetKernelCanonicalIntegration g
  let K := D.input h V
  let A := (chartHigherDegree K).normalize ζ
  let U := chartHigherDegree ((G.selfPart j (chartHigherDegree K)).normalize ζ)
  let W := chartHigherDegree ((G.branchingPart j K).normalize ζ)
  let c := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
  let u := ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2)
  let v := ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2)
  let X := (chartHigherDegree K).normAt κ b s
  let t := s / 2
  have hstep : chartHigherDegree ((D.step h V).normalize ζ) = (A.add U).add W :=
    chartHigherDegree_integration_normalize g j K ζ
  have hA : G.OneStepEstimate j κ b s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    S.oneStepEstimate b (1 / 96) ζ hb le_rfl
  have hcarry : A.normAt κ b t ≤ c * X :=
    preparedParent_higherDegree_carry_le K ζ hz κ b s S.kappa_nonneg hb.le S.scale_pos
  have hself : U.normAt κ b t ≤ u * X :=
    (chartHigherDegree_normAt_le _ κ b t).trans
      (((G.selfPart j (chartHigherDegree K)).normalize ζ).normAt_half_le_pretrimNorm κ b s
        S.kappa_nonneg S.scale_pos.le |>.trans
        (G.selfPart_pretrimNorm_le_of_oneStepNormEstimate j κ b s c₁ cΓ
          jetKernelOneStepSelfConstant (1 / 96) ζ hA hz hreserve (chartHigherDegree K)))
  have hbranch : W.normAt κ b t ≤ v :=
    (chartHigherDegree_normAt_le _ κ b t).trans
      (((G.branchingPart j K).normalize ζ).normAt_half_le_pretrimNorm κ b s
        S.kappa_nonneg S.scale_pos.le |>.trans
        (G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ b s c₁ cΓ
          jetKernelOneStepSelfConstant (1 / 96) ζ hA hz hreserve K x hx hV
          (div_nonneg S.line_pos.le S.gram_pos.le) hsmall))
  have ht : 0 ≤ t := (half_pos S.scale_pos).le
  have hsum : ((A.add U).add W).normAt κ b t ≤ (c + u) * X + v := by
    calc
      _ ≤ A.normAt κ b t + U.normAt κ b t + W.normAt κ b t :=
        add_add_normAt_le A U W κ b t ht
      _ ≤ c * X + u * X + v := add_le_add (add_le_add hcarry hself) hbranch
      _ = _ := by rw [add_mul]
  calc
    _ = ((A.add U).add W).normAt κ b t :=
      congrArg (fun T : JetKernel D.p => T.normAt κ b t) hstep
    _ ≤ _ := hsum

end TiltedIsing.Impl.Reference.GMT17NativeShell
