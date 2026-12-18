-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryFirstVariations
import Mathlib.Tactic

/-! # Initial directions of the finite flow

 Only the irrelevant derivative acts on an
initial direction, so every step pays exactly the chosen decay q.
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
/-- Exact initial-direction contraction through every scale. -/
theorem jetKernelFiniteHistoryMap_fderiv_initial_bound_of_control
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (v : JetKernelTreeFlowSpace p C D 0) :
    ∀ h (hh : h ≤ j + 1),
      ‖fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I₀, 0) (v, 0)‖ ≤
        jetFlowDecay ^ h * ‖v‖ := by
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  intro h
  induction h with
  | zero =>
    intro hh
    change ‖fderiv ℂ (ContinuousLinearMap.fst ℂ (JetKernelTreeFlowSpace p C D 0)
      (Fin (j + 1) → JetFlowLocalVector × ℂ)) (I₀, 0) (v, 0)‖ ≤ _
    rw [ContinuousLinearMap.fderiv]
    simp
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    have he := jetKernelFiniteHistoryMap_fderiv_step_of_control C bounds g D H j S hd htrim I₀ ctl h hj (v, 0)
    have hp : jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ (v, 0) = 0 := rfl
    have hr : jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩ (v, 0) = 0 := rfl
    dsimp only at he
    rw [he, LinearIsometryEquiv.norm_map, hp, hr]
    apply (ctl.step_irrelevant_bound h hj _).trans
    apply (mul_le_mul_of_nonneg_left (ih (by omega)) hq).trans_eq
    rw [pow_succ]
    ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryMap_fderiv_initial_bound_of_control`

```lean
theorem jetKernelFiniteHistoryMap_fderiv_initial_bound_of_control
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (v: JetKernelTreeFlowSpace p C D 0):
 ∀ h (hh: h ≤ j + 1),
 ‖fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I₀, 0) (v, 0)‖ ≤
 jetFlowDecay ^ h * ‖v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
