-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistorySecondCausality
import Mathlib.Tactic

/-! # The all-scale second-variation bound

Theorem 5.17 [`thm:conditional-renormalized-trees`]. This is the finite Duhamel
estimate for the actual flow, including normalization derivatives.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

set_option backward.isDefEq.respectTransparency false in
/-- The actual second-variation norm satisfies the sharp carry recurrence. -/
theorem jetKernelHistoryMarkedSecond_step_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k l : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ)
    (h : ℕ) (hh : h ≤ j) (hk : max k.val l.val ≤ h) :
    ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (h + 1) (by omega)‖ ≤
      jetFlowDecay * ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h (by omega)‖ +
        (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 * ‖v‖ * ‖w‖) *
          jetFlowDecay ^ (h - k.val) * jetFlowDecay ^ (h - l.val) := by
  let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
  let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh
  let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
  let z := jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h (by omega)
  let V := jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ k v h hh
  let W := jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ l w h hh
  have he := jetKernelFiniteHistoryMap_secondDerivative_step_of_control C bounds g D H j S hd htrim
    I₀ ctl h hh (jetFlowScaleDirection k v) (jetFlowScaleDirection l w)
  change jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (h + 1) (by omega) =
    e (fderiv ℂ T x ((z, 0), 0) + fderiv ℂ (fderiv ℂ T) x V W) at he
  rw [he, e.norm_map]
  have hv := jetKernelHistoryMarkedInput_norm_le_of_control C bounds g D H j S hd htrim
    I₀ ctl k v h hh (by omega)
  have hw := jetKernelHistoryMarkedInput_norm_le_of_control C bounds g D H j S hd htrim
    I₀ ctl l w h hh (by omega)
  have hB : 0 ≤ C.calculusSecondConstant :=
    (jetFlow_calculus_step_constants_nonneg C bounds.cR_ge_one).2.2
  have hquad : ‖fderiv ℂ (fderiv ℂ T) x V W‖ ≤
      C.calculusSecondConstant * ‖V‖ * ‖W‖ := by
    calc
      _ ≤ ‖fderiv ℂ (fderiv ℂ T) x V‖ * ‖W‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℂ (fderiv ℂ T) x‖ * ‖V‖) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ctl.step_second_bound h hh) (norm_nonneg _)) (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply add_le_add (ctl.step_irrelevant_bound h hh z)
  apply hquad.trans
  calc
    _ ≤ C.calculusSecondConstant *
        (C.calculusMarkConstant * jetFlowDecay ^ (h - k.val) * ‖v‖) *
        (C.calculusMarkConstant * jetFlowDecay ^ (h - l.val) * ‖w‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv hB) hw (norm_nonneg _)
        (mul_nonneg hB (le_trans (norm_nonneg _) hv))
    _ = _ := by ring

/-- The all-scale two-mark estimate for the actual canonical finite flow.
Its constant is independent of the terminal scale and both marked scales. -/
theorem jetKernelHistoryMarkedSecond_bound_of_control
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k l : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ) :
    ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (j + 1) (by omega)‖ ≤
      (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay)) *
        jetFlowDecay ^ (j - min k.val l.val) * ‖v‖ * ‖w‖ := by
  let b := C.calculusSecondConstant * C.calculusMarkConstant ^ 2 * ‖v‖ * ‖w‖
  let u : ℕ → ℝ := fun h => if hh : h ≤ j + 1 then
    ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h hh‖ else 0
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hB : 0 ≤ C.calculusSecondConstant :=
    (jetFlow_calculus_step_constants_nonneg C bounds.cR_ge_one).2.2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hu (h : ℕ) : 0 ≤ u h := by dsimp [u]; split <;> positivity
  have hz : u (max k.val l.val) ≤ 0 := by
    rw [show u (max k.val l.val) =
      ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (max k.val l.val) (by omega)‖ by
        simp only [u, dif_pos (show max k.val l.val ≤ j + 1 by omega)]]
    rw [jetKernelHistoryMarkedSecond_eq_zero_of_late C bounds g D H j S hd htrim I₀ ctl k l v w _ _ le_rfl,
      norm_zero]
  have hs (h : ℕ) (hk : max k.val l.val ≤ h) :
      u (h + 1) ≤ jetFlowDecay * u h + b * jetFlowDecay ^ (h - k.val) * jetFlowDecay ^ (h - l.val) := by
    by_cases hh : h ≤ j
    · simpa only [u, dif_pos (show h + 1 ≤ j + 1 by omega), dif_pos (show h ≤ j + 1 by omega), b]
        using jetKernelHistoryMarkedSecond_step_bound C bounds g D H j S hd htrim I₀ ctl k l v w h hh hk
    · rw [show u (h + 1) = 0 by simp only [u, dif_neg (show ¬h + 1 ≤ j + 1 by omega)]]
      exact add_nonneg (mul_nonneg hq (hu h)) (by positivity)
  have ht := jetTwoMark_recurrence_bound u jetFlowDecay b hq hq1 hb k.val l.val hz hs j (by omega)
  simpa only [u, dif_pos (show j + 1 ≤ j + 1 from le_rfl)] using
    ht.trans_eq (by dsimp [b]; ring)

include bounds

/-- All-scale second derivatives with the analytic and jet-control
premises discharged by the actual admissible finite flow. -/
theorem jetKernelFiniteHistoryMap_secondDerivative_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (k l : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ) :
    ‖fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl))
        (I₀, 0) (jetFlowScaleDirection k v) (jetFlowScaleDirection l w)‖ ≤
      (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay)) *
        jetFlowDecay ^ (j - min k.val l.val) * ‖v‖ * ‖w‖ := by
  exact jetKernelHistoryMarkedSecond_bound_of_control C bounds g D H j S hd htrim I₀
    (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ) k l v w

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryMarkedSecond_step_bound`

```lean
theorem jetKernelHistoryMarkedSecond_step_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k l: Fin (j + 1)) (v w: JetFlowLocalVector × ℂ)
 (h: ℕ) (hh: h ≤ j) (hk: max k.val l.val ≤ h):
 ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (h + 1) (by omega)‖ ≤
 jetFlowDecay * ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h (by omega)‖ +
 (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 * ‖v‖ * ‖w‖) *
 jetFlowDecay ^ (h - k.val) * jetFlowDecay ^ (h - l.val)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelHistoryMarkedSecond_bound_of_control`

```lean
theorem jetKernelHistoryMarkedSecond_bound_of_control
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k l: Fin (j + 1)) (v w: JetFlowLocalVector × ℂ):
 ‖jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (j + 1) (by omega)‖ ≤
 (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay)) *
 jetFlowDecay ^ (j - min k.val l.val) * ‖v‖ * ‖w‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_secondDerivative_bound`

```lean
theorem jetKernelFiniteHistoryMap_secondDerivative_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (k l: Fin (j + 1)) (v w: JetFlowLocalVector × ℂ):
 ‖fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl))
 (I₀, 0) (jetFlowScaleDirection k v) (jetFlowScaleDirection l w)‖ ≤
 (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay)) *
 jetFlowDecay ^ (j - min k.val l.val) * ‖v‖ * ‖w‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
