-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelUniformStepJets
import Mathlib.Tactic

/-! # Uniform derivatives of the actual normalized history step

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The estimate is on the
entire joint map, including every normalization derivative of the carry.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The local-plus-irrelevant input map has a degree-uniform bound. -/
theorem jetKernelFlowInputChart_norm_le
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (x : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) :
    ‖jetKernelFlowInputChart p Q x‖ ≤ (1 + (6 * Q.ρ ^ 2 + Q.ρ ^ 4)) * ‖x‖ := by
  have hL : 0 ≤ 6 * Q.ρ ^ 2 + Q.ρ ^ 4 := by positivity
  change ‖jetKernelIrrelevantInput p Q x.1 + jetKernelLocalInput p Q x.2‖ ≤ _
  apply (norm_add_le _ _).trans
  change ‖x.1‖ + ‖jetKernelLocalInput p Q x.2‖ ≤ _
  have hl := jetKernelLocalInput_norm_le p Q x.2
  have hfst := norm_fst_le x
  have hsnd := mul_le_mul_of_nonneg_left (norm_snd_le x) hL
  nlinarith only [hl, hfst, hsnd]

/-- The actual half-scale joint step, with its trimming dependency
discharged by the chosen uniform constants. -/
@[expose] noncomputable def jetKernelControlledJointStep
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (g : JetKernelOneStepPairingData p) (D : InfraredShellData) (h : ℕ)
    (S : JetKernelTreeShellControl g C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : JetSamplingKernel.Valid D (h + 1)) (ζ : ℂ) :=
  S.jointHistoryStep (jetKernelTreeFlowNormParameters C D h) C.κ_pos D (h + 1) hd
    C.gram_reserve C.cR (by have hh := bounds.cR_ge_one; linarith)
    (by intro K; simpa only [jetKernelTreeFlowNormParameters, infraredScale_succ]
          using bounds.trim_bound D h hd p K) ζ

set_option backward.isDefEq.respectTransparency false in
/-- Analyticity, a uniform first derivative bound, and a uniform full
Hessian bound at every admissible scale input. -/
theorem jetKernelControlledJointStep_uniform_jets
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (g : JetKernelOneStepPairingData p) (D : InfraredShellData) (h : ℕ)
    (S : JetKernelTreeShellControl g C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : JetSamplingKernel.Valid D (h + 1)) (ζ : ℂ)
    (I : JetKernelTreeFlowSpace p C D h) (l : JetFlowLocalVector)
    (hI : ‖I‖ ≤ C.calculusFlowRadius)
    (hV : ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h) (I, l)‖ ≤ C.inputRadius)
    (hζ : ‖ζ - 1‖ ≤ C.ε₀) :
    let T := jetKernelControlledJointStep C bounds g D h S hd ζ
    AnalyticAt ℂ T ((I, l), 0) ∧
      ‖fderiv ℂ T ((I, l), 0)‖ ≤ C.calculusFirstConstant ∧
      ‖fderiv ℂ (fderiv ℂ T) ((I, l), 0)‖ ≤ C.calculusSecondConstant := by
  dsimp only
  let Q := jetKernelTreeFlowNormParameters C D h
  let T := jetKernelControlledJointStep C bounds g D h S hd ζ
  let x := ((I, l), (0 : ℂ))
  have hr := jetFlow_calculus_step_reserves C bounds.cR_ge_one
  have hcR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans bounds.cR_ge_one
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hlam : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hCs : 0 ≤ jetKernelSelfConstant C.cΓ C.ρ := by
    unfold jetKernelSelfConstant
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    positivity
  have hball (y : (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ)
      (hy : y ∈ ball x C.calculusStepRadius) :
      ‖y.1.1‖ ≤ C.calculusFlowRadius + C.calculusStepRadius ∧
      ‖jetKernelFlowInputChart p Q y.1‖ ≤ C.calculusStepInput ∧ ‖ζ + y.2 - 1‖ < 1 / 96 := by
    let d := ‖y - x‖
    have hdist : d < C.calculusStepRadius := by simpa only [mem_ball, dist_eq_norm] using hy
    have hpair : ‖y.1 - (I, l)‖ ≤ d := norm_fst_le (y - x)
    have hIdiff : ‖y.1.1 - I‖ ≤ d := (norm_fst_le (y.1 - (I, l))).trans hpair
    have hη : ‖y.2‖ ≤ d := by
      have hh := norm_snd_le (y - x)
      change ‖y.2 - 0‖ ≤ d at hh
      simpa only [sub_zero] using hh
    have hIdom : ‖y.1.1‖ ≤ C.calculusFlowRadius + C.calculusStepRadius := by
      have hh := norm_add_le (y.1.1 - I) I
      rw [sub_add_cancel] at hh
      linarith
    have hmap : ‖jetKernelFlowInputChart p Q y.1 - jetKernelFlowInputChart p Q (I, l)‖ ≤
        (1 + C.CLoc) * d := by
      rw [← map_sub]
      have hh := jetKernelFlowInputChart_norm_le p Q (y.1 - (I, l))
      change _ ≤ (1 + C.CLoc) * ‖y.1 - (I, l)‖ at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
    have hVdom : ‖jetKernelFlowInputChart p Q y.1‖ ≤ C.calculusStepInput := by
      have hh := norm_add_le
        (jetKernelFlowInputChart p Q y.1 - jetKernelFlowInputChart p Q (I, l))
        (jetKernelFlowInputChart p Q (I, l))
      rw [sub_add_cancel] at hh
      have hm := mul_le_mul_of_nonneg_left hdist.le (by positivity : 0 ≤ 1 + C.CLoc)
      dsimp only [JetFlowConstants.calculusStepInput]
      linarith
    have hζdom : ‖ζ + y.2 - 1‖ < 1 / 96 := by
      rw [show ζ + y.2 - 1 = (ζ - 1) + y.2 by ring]
      have hh := norm_add_le (ζ - 1) y.2
      linarith [bounds.radius_le, hr.2.1]
    exact ⟨hIdom, hVdom, hζdom⟩
  have ha : AnalyticOnNhd ℂ T (ball x C.calculusStepRadius) := by
    intro y hy
    have hb := hball y hy
    apply S.jointHistoryStep_analyticAt Q C.κ_pos D (h + 1) hd C.gram_reserve C.cR hcR
      (by intro K; simpa only [Q, jetKernelTreeFlowNormParameters, infraredScale_succ]
            using bounds.trim_bound D h hd p K) ζ y.1.1 y.1.2 y.2 hb.2.2
    rw [← one_div]
    apply (lt_div_iff₀ (div_pos C.c₁_pos C.cΓ_pos)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb.2.1 hlam, hr.2.2.2]
  have hb : ∀ y ∈ ball x C.calculusStepRadius, ‖T y‖ ≤ C.calculusStepOutput := by
    intro y hy
    have hyb := hball y hy
    have hs : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q y.1‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hyb.2.1 hlam).trans hr.2.2.2.le
    apply (S.jointHistoryStep_norm_le Q C.κ_pos D (h + 1) hd C.gram_reserve C.cR hcR
      (by intro K; simpa only [Q, jetKernelTreeFlowNormParameters, infraredScale_succ]
            using bounds.trim_bound D h hd p K) ζ y.1.1 y.1.2 y.2 hyb.2.2 hs).trans
    apply add_le_add (mul_le_mul_of_nonneg_left hyb.1 (Real.rpow_nonneg (by norm_num) _))
    apply mul_le_mul _ hyb.2.1 (norm_nonneg _) (by positivity [hr.2.2.1])
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hyb.2.1 (by positivity))) hcR
  exact ⟨ha x (mem_ball_self hr.1),
    jetAnalytic_fderiv_norm_le_of_ball_bound T x _ _ hr.1 ha.differentiableOn hb,
    jetAnalytic_hessian_norm_le_of_ball_bound T x _ _ hr.1 ha hb⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFlowInputChart_norm_le`

```lean
theorem jetKernelFlowInputChart_norm_le
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters)
 (x: JetKernelTreeFiniteSpace p Q × JetFlowLocalVector):
 ‖jetKernelFlowInputChart p Q x‖ ≤ (1 + (6 * Q.ρ ^ 2 + Q.ρ ^ 4)) * ‖x‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelControlledJointStep_uniform_jets`

```lean
theorem jetKernelControlledJointStep_uniform_jets
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (bounds: JetFlowCalculusBounds C)
 (g: JetKernelOneStepPairingData p) (D: InfraredShellData) (h: ℕ)
 (S: JetKernelTreeShellControl g C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: JetSamplingKernel.Valid D (h + 1)) (ζ : ℂ)
 (I: JetKernelTreeFlowSpace p C D h) (l: JetFlowLocalVector)
 (hI: ‖I‖ ≤ C.calculusFlowRadius)
 (hV: ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h) (I, l)‖ ≤ C.inputRadius)
 (hζ : ‖ζ - 1‖ ≤ C.ε₀):
 let T := jetKernelControlledJointStep C bounds g D h S hd ζ
 AnalyticAt ℂ T ((I, l), 0) ∧
 ‖fderiv ℂ T ((I, l), 0)‖ ≤ C.calculusFirstConstant ∧
 ‖fderiv ℂ (fderiv ℂ T) ((I, l), 0)‖ ≤ C.calculusSecondConstant
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
