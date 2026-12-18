-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryInitialVariations
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryLipschitz
import Mathlib.Tactic

/-! # Closed-history initial differences

 The physical history is allowed to lie on
the boundary of the prescribed coefficient bounds.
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

include bounds

/-- Propagate two admissible initial kernels along the same closed
prescribed history, retaining constant one in the irrelevant norm. -/
theorem jetKernelFiniteHistoryMap_initial_difference_closed
    (u v : JetKernelTreeFlowSpace p C D 0)
    (hu : ‖u‖ ≤ 3 * C.cS * C.ε₀) (hv : ‖v‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    ∀ h (hh : h ≤ j + 1),
      ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (u, 0) -
        jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (v, 0)‖ ≤
          jetFlowDecay ^ h * ‖u - v‖ := by
  have hmodelu := jetKernelFiniteHistoryMap_admissible_point C bounds g D H j S hd htrim u hu hlocal hζ
  have hmodelv := jetKernelFiniteHistoryMap_admissible_point C bounds g D H j S hd htrim v hv hlocal hζ
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  intro h
  induction h with
  | zero => intro hh; simp only [jetKernelFiniteHistoryMap, pow_zero, one_mul, le_refl]
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    have hl : ‖jetFlowLocalEncode (H.localCoefficients h)‖ ≤ C.ε₀ := by
      exact (jetFlowLocalEncode_norm_le_magnitude _).trans (hlocal h hj)
    have hz : ‖H.normalization h + (0 : ℂ) - 1‖ < 1 / 96 := by
      rw [add_zero]
      exact (hζ h hj).trans_lt (by linarith [bounds.radius_le])
    rw [jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hj (u, 0),
      jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hj (v, 0)]
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
    apply (jetKernelFiniteHistoryStep_initial_contraction C bounds.cR_ge_one g D H j S hd htrim
      C.ε₀ C.epsilon_pos.le le_rfl h hj (jetFlowLocalEncode (H.localCoefficients h)) 0 hl hz
      _ _ (hmodelu.2 h (by omega)).2.2 (hmodelv.2 h (by omega)).2.2).trans
    apply (mul_le_mul_of_nonneg_left (ih (by omega)) hq).trans_eq
    rw [pow_succ]
    ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryMap_initial_difference_closed`

```lean
theorem jetKernelFiniteHistoryMap_initial_difference_closed
 (u v: JetKernelTreeFlowSpace p C D 0)
 (hu: ‖u‖ ≤ 3 * C.cS * C.ε₀) (hv: ‖v‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 ∀ h (hh: h ≤ j + 1),
 ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (u, 0) -
 jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (v, 0)‖ ≤
 jetFlowDecay ^ h * ‖u - v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
