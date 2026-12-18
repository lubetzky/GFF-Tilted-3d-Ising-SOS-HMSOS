-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryMarkedInputs
public import TiltedIsing.Impl.RG.JetKernelSecondDerivativePropagation
import Mathlib.Tactic

/-! # Causality of actual second variations

 The second variation vanishes until both
history marks have entered the finite canonical trajectory.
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

/-- The actual two-mark second variation of the finite trajectory. -/
@[expose] noncomputable def jetKernelHistoryMarkedSecond
    (I₀ : JetKernelTreeFlowSpace p C D 0) (k l : Fin (j + 1))
    (v w : JetFlowLocalVector × ℂ) (h : ℕ) (hh : h ≤ j + 1) :
    JetKernelTreeFlowSpace p C D h :=
  fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh))
    (I₀, 0) (jetFlowScaleDirection k v) (jetFlowScaleDirection l w)

/-- A late mark has zero input to the current joint step. -/
theorem jetKernelHistoryMarkedInput_eq_zero_of_late
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ) (h : ℕ) (hh : h ≤ j)
    (hk : h < k.val) :
    jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ k v h hh = 0 := by
  have hz := (jetKernelHistoryMarkedFirst_bound_of_control C bounds g D H j S hd htrim
    I₀ ctl k v h (by omega)).1 (by omega)
  have ha : (⟨h, by omega⟩ : Fin (j + 1)) ≠ k := by
    intro he; have := congrArg Fin.val he; dsimp at this; omega
  have hs := jetFlowSelectors_scaleDirection (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ k v
  rw [if_neg ha] at hs
  have hP : jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ (jetFlowScaleDirection k v) = 0 := congrArg Prod.fst hs
  have hR : jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ (jetFlowScaleDirection k v) = 0 := congrArg Prod.snd hs
  simp only [jetKernelHistoryMarkedInput, hz, hP, hR]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- No second variation occurs before the later marked scale. -/
theorem jetKernelHistoryMarkedSecond_eq_zero_of_late
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k l : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ) :
    ∀ h (hh : h ≤ j + 1), h ≤ max k.val l.val →
      jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h hh = 0 := by
  intro h
  induction h with
  | zero =>
    intro hh hk
    change fderiv ℂ (fderiv ℂ (ContinuousLinearMap.fst ℂ (JetKernelTreeFlowSpace p C D 0)
      (Fin (j + 1) → JetFlowLocalVector × ℂ))) (I₀, 0) _ _ = 0
    have heq : fderiv ℂ (ContinuousLinearMap.fst ℂ (JetKernelTreeFlowSpace p C D 0)
        (Fin (j + 1) → JetFlowLocalVector × ℂ)) = fun _ => ContinuousLinearMap.fst ℂ
          (JetKernelTreeFlowSpace p C D 0) (Fin (j + 1) → JetFlowLocalVector × ℂ) :=
        by
          funext y
          exact ContinuousLinearMap.fderiv _
    rw [heq]
    rw [fderiv_const_apply]
    rfl
  | succ h ih =>
    intro hh hk
    have hj : h ≤ j := by omega
    have hz := ih (by omega) (by omega)
    have he := jetKernelFiniteHistoryMap_secondDerivative_step_of_control C bounds g D H j S hd htrim
      I₀ ctl h hj (jetFlowScaleDirection k v) (jetFlowScaleDirection l w)
    change jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w (h + 1) hh =
      _ at he
    change _ = (jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h))
      (fderiv ℂ _ _ ((jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h (by omega), 0), 0) +
        fderiv ℂ (fderiv ℂ _) _
          (jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ k v h hj)
          (jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ l w h hj)) at he
    rw [he, hz]
    have hk' : h < k.val ∨ h < l.val := by omega
    rcases hk' with hk' | hl'
    · rw [jetKernelHistoryMarkedInput_eq_zero_of_late C bounds g D H j S hd htrim I₀ ctl k v h hj hk']
      simp
      change (fderiv ℂ _ _) 0 = 0
      exact map_zero _
    · rw [jetKernelHistoryMarkedInput_eq_zero_of_late C bounds g D H j S hd htrim I₀ ctl l w h hj hl']
      simp
      change (fderiv ℂ _ _) 0 = 0
      exact map_zero _

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryMarkedInput_eq_zero_of_late`

```lean
theorem jetKernelHistoryMarkedInput_eq_zero_of_late
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k: Fin (j + 1)) (v: JetFlowLocalVector × ℂ) (h: ℕ) (hh: h ≤ j)
 (hk: h < k.val):
 jetKernelHistoryMarkedInput C g D H j S hd htrim I₀ k v h hh = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelHistoryMarkedSecond_eq_zero_of_late`

```lean
theorem jetKernelHistoryMarkedSecond_eq_zero_of_late
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k l: Fin (j + 1)) (v w: JetFlowLocalVector × ℂ):
 ∀ h (hh: h ≤ j + 1), h ≤ max k.val l.val →
 jetKernelHistoryMarkedSecond C g D H j S hd htrim I₀ k l v w h hh = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
