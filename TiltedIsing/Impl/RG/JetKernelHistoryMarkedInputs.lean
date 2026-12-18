-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryFirstVariations
import Mathlib.Tactic

/-! # Bounds for the two marked inputs to a one-step Hessian

Theorem 5.17 [`thm:conditional-renormalized-trees`]. At the insertion scale
the selected local/normalization direction is present; at later scales
only the propagated irrelevant first variation is present.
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

/-- The actual full marked direction entering the h-th joint step. -/
@[expose] noncomputable def jetKernelHistoryMarkedInput
    (I₀ : JetKernelTreeFlowSpace p C D 0) (k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ)
    (h : ℕ) (hh : h ≤ j) :
    (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ :=
  ((jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h (by omega),
    jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ (jetFlowScaleDirection k v)),
      jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ (jetFlowScaleDirection k v))

/-- The Hessian-input bound retains geometric memory from the actual
marked scale, with a common constant independent of h and j. -/
theorem jetKernelHistoryMarkedInput_norm_le_of_control
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ) (h : ℕ) (hh : h ≤ j) (hk : k.val ≤ h) :
    ‖jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ k v h hh‖ ≤
      C.calculusMarkConstant * jetFlowDecay ^ (h - k.val) * ‖v‖ := by
  have hq : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC0 : 0 ≤ C.calculusFirstConstant :=
    (jetFlow_calculus_step_constants_nonneg C bounds.cR_ge_one).2.1
  have hA : 1 ≤ C.calculusMarkConstant := by
    unfold JetFlowConstants.calculusMarkConstant
    apply (le_div_iff₀ hq).mpr
    nlinarith only [hq1, hC0]
  have hCA : C.calculusFirstConstant ≤ C.calculusMarkConstant * jetFlowDecay := by
    have hh' : C.calculusMarkConstant * jetFlowDecay = C.calculusFirstConstant + 1 :=
      div_mul_cancel₀ _ hq.ne'
    linarith
  let a : Fin (j + 1) := ⟨h, by omega⟩
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a
  have hsel := jetFlowSelectors_scaleDirection (JetKernelTreeFlowSpace p C D 0) j a k v
  have hfirst := jetKernelHistoryMarkedFirst_bound_of_control C bounds g D H j S hd htrim I₀ ctl k v h (by omega)
  by_cases heq : h = k.val
  · have ha : a = k := Fin.ext heq
    rw [if_pos ha] at hsel
    have hP : P (jetFlowScaleDirection k v) = v.1 := congrArg Prod.fst hsel
    have hR : R (jetFlowScaleDirection k v) = v.2 := congrArg Prod.snd hsel
    have hz := hfirst.1 (by omega)
    change ‖((jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h (by omega),
      P (jetFlowScaleDirection k v)), R (jetFlowScaleDirection k v))‖ ≤ _
    rw [hz, hP, hR, show h - k.val = 0 by omega, pow_zero, mul_one]
    have hn : ‖(((0 : JetKernelTreeFlowSpace p C D h), v.1), v.2)‖ = ‖v‖ := by
      simp only [Prod.norm_def, norm_zero]
      change max (max 0 ‖v.1‖) ‖v.2‖ = max ‖v.1‖ ‖v.2‖
      rw [max_eq_right (norm_nonneg _)]
    rw [hn]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg v)
  · have ha : a ≠ k := by intro hh'; exact heq (congrArg Fin.val hh')
    rw [if_neg ha] at hsel
    have hP : P (jetFlowScaleDirection k v) = 0 := congrArg Prod.fst hsel
    have hR : R (jetFlowScaleDirection k v) = 0 := congrArg Prod.snd hsel
    change ‖((jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h (by omega),
      P (jetFlowScaleDirection k v)), R (jetFlowScaleDirection k v))‖ ≤ _
    rw [hP, hR]
    have hn (z : JetKernelTreeFlowSpace p C D h) : ‖((z, (0 : JetFlowLocalVector)), (0 : ℂ))‖ = ‖z‖ := by
      simp only [Prod.norm_def, norm_zero]
      change max (max ‖z‖ 0) 0 = ‖z‖
      rw [max_eq_left (norm_nonneg z), max_eq_left (norm_nonneg z)]
    rw [hn]
    apply (hfirst.2 (by omega)).trans
    calc
      _ ≤ (C.calculusMarkConstant * jetFlowDecay) * jetFlowDecay ^ (h - k.val - 1) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (pow_nonneg hq.le _)) (norm_nonneg _)
      _ = _ := by
        have hp : jetFlowDecay ^ (h - k.val) = jetFlowDecay ^ (h - k.val - 1) * jetFlowDecay := by
          conv_lhs => rw [show h - k.val = (h - k.val - 1) + 1 by omega]
          rw [pow_succ]
        rw [hp]
        ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryMarkedInput_norm_le_of_control`

```lean
theorem jetKernelHistoryMarkedInput_norm_le_of_control
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k: Fin (j + 1)) (v: JetFlowLocalVector × ℂ) (h: ℕ) (hh: h ≤ j) (hk: k.val ≤ h):
 ‖jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ k v h hh‖ ≤
 C.calculusMarkConstant * jetFlowDecay ^ (h - k.val) * ‖v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
