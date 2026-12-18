-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryMarkedInputs
public import TiltedIsing.Impl.RG.JetKernelJointLocalDerivative
import Mathlib.Tactic

/-! # Propagation of a sharp local insertion

 The local insertion is charged only once;
every later step acts solely on its irrelevant first variation.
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
/-- An arbitrary sharp bound at the marked insertion propagates with
constant-one geometric memory on the actual trajectory. -/
theorem jetKernelHistoryMarkedFirst_local_bound_of_insertion
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k : Fin (j + 1)) (M : JetFlowLocalVector) (b : ℝ)
    (hb : ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g k) D k (S k (by omega))
      (hd k (by omega)) (H.normalization k))
        (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)) ((0, M), 0)‖ ≤ b) :
    ∀ h (hh : h ≤ j + 1), k.val < h →
      ‖jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k (M, 0) h hh‖ ≤
        jetFlowDecay ^ (h - k.val - 1) * b := by
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  intro h
  induction h with
  | zero => intro hh hk; omega
  | succ h ih =>
    intro hh hk
    have hj : h ≤ j := by omega
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
    let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a
    let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a
    have he := jetKernelFiniteHistoryMap_fderiv_step_of_control C bounds g D H j S hd htrim
      I₀ ctl h hj (jetFlowScaleDirection k (M, 0))
    change jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k (M, 0) (h + 1) hh =
      e (fderiv ℂ _ _ ((jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k (M, 0) h (by omega),
        P (jetFlowScaleDirection k (M, 0))), R (jetFlowScaleDirection k (M, 0)))) at he
    have hsel := jetFlowSelectors_scaleDirection (JetKernelTreeFlowSpace p C D 0) j a k (M, 0)
    by_cases heq : h = k.val
    · have ha : a = k := Fin.ext heq
      rw [if_pos ha] at hsel
      have hP : P (jetFlowScaleDirection k (M, 0)) = M := congrArg Prod.fst hsel
      have hR : R (jetFlowScaleDirection k (M, 0)) = 0 := congrArg Prod.snd hsel
      have hz := (jetKernelHistoryMarkedFirst_bound_of_control C bounds g D H j S hd htrim
        I₀ ctl k (M, 0) h (by omega)).1 (by omega)
      rw [he, e.norm_map, hz, hP, hR, show h + 1 - k.val - 1 = 0 by omega, pow_zero, one_mul]
      subst h
      exact hb
    · have ha : a ≠ k := by intro he; exact heq (congrArg Fin.val he)
      rw [if_neg ha] at hsel
      have hP : P (jetFlowScaleDirection k (M, 0)) = 0 := congrArg Prod.fst hsel
      have hR : R (jetFlowScaleDirection k (M, 0)) = 0 := congrArg Prod.snd hsel
      rw [he, e.norm_map, hP, hR]
      apply (ctl.step_irrelevant_bound h hj _).trans
      apply (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) hq).trans_eq
      rw [show h + 1 - k.val - 1 = (h - k.val - 1) + 1 by omega, pow_succ]
      ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryMarkedFirst_local_bound_of_insertion`

```lean
theorem jetKernelHistoryMarkedFirst_local_bound_of_insertion
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k: Fin (j + 1)) (M: JetFlowLocalVector) (b: ℝ)
 (hb: ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g k) D k (S k (by omega))
 (hd k (by omega)) (H.normalization k))
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)) ((0, M), 0)‖ ≤ b):
 ∀ h (hh: h ≤ j + 1), k.val < h →
 ‖jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k (M, 0) h hh‖ ≤
 jetFlowDecay ^ (h - k.val - 1) * b
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
