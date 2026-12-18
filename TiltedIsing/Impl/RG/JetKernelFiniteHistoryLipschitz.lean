-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryInitialContraction
import Mathlib.Tactic

/-! # All-scale initial-input Lipschitz bound

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
Every scale pays the sharp derivative contraction, once. The constants
and the bound are independent of any degree or spatial-range cutoff.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (hcR : 1 ≤ C.cR)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

include hcR hε hεC

/-- Uniform propagation of arbitrary initial-input differences while
all local and normalization coordinates of the history are fixed. -/
theorem jetKernelFiniteHistoryMap_initial_difference_bound
    (t : Fin (j + 1) → JetFlowLocalVector × ℂ)
    (u v : JetKernelTreeFlowSpace p C D 0)
    (hu : (u, t) ∈ jetFlowAnalyticPolydisc C H j ε)
    (hv : (v, t) ∈ jetFlowAnalyticPolydisc C H j ε) :
    ∀ h (hh : h ≤ j + 1),
      ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (u, t) -
        jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (v, t)‖ ≤
          jetFlowDecay ^ h * ‖u - v‖ := by
  obtain ⟨_, hmodel⟩ := jetKernelFiniteHistoryMap_on_polydisc C hcR g D H j ε hε hεC S hd htrim
  have hq0 : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hbound (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
      (hx : x ∈ jetFlowAnalyticPolydisc C H j ε) (h : ℕ) (hh : h ≤ j + 1) :
      ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x‖ ≤
        3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2 := by
    apply (hmodel x hx h hh).2.trans
    apply add_le_add _ le_rfl
    exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le (n := h)) (norm_nonneg x.1)).trans_eq
      (one_mul ‖x.1‖)).trans hx.1.le
  intro h
  induction h with
  | zero => intro hh; simp only [jetKernelFiniteHistoryMap, pow_zero, one_mul, le_refl]
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let l := jetFlowLocalEncode (H.localCoefficients h) + (t a).1
    have hl : ‖l‖ ≤ ε := (hu.2 a).1.le
    have hz : ‖H.normalization h + (t a).2 - 1‖ < 1 / 96 :=
      (hu.2 a).2.trans_le (hεC.trans (C.epsilon_le.trans (min_le_left _ _)))
    rw [jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hj (u, t),
      jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hj (v, t)]
    apply (jetKernelFiniteHistoryStep_initial_contraction C hcR g D H j S hd htrim ε hε hεC
      h hj l (t a).2 hl hz _ _ (hbound (u, t) hu h (by omega))
        (hbound (v, t) hv h (by omega))).trans
    apply (mul_le_mul_of_nonneg_left (ih (by omega)) hq0).trans_eq
    rw [pow_succ]
    ring

/-- Literal initial-input Lipschitz clause on the
canonical complete chart. -/
theorem jetKernelFiniteHistoryMap_initial_lipschitz
    (x y : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
    (hx : x ∈ jetFlowAnalyticPolydisc C H j ε)
    (hy : y ∈ jetFlowAnalyticPolydisc C H j ε) (hxy : x.2 = y.2) :
    ‖jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl x -
      jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl y‖ ≤
        jetFlowDecay ^ (j + 1) * ‖x.1 - y.1‖ := by
  rcases x with ⟨u, t⟩
  rcases y with ⟨v, t'⟩
  change t = t' at hxy
  subst t'
  exact jetKernelFiniteHistoryMap_initial_difference_bound C hcR g D H j ε hε hεC S hd htrim
    t u v hx hy (j + 1) le_rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryMap_initial_difference_bound`

```lean
theorem jetKernelFiniteHistoryMap_initial_difference_bound
 (t: Fin (j + 1) → JetFlowLocalVector × ℂ)
 (u v: JetKernelTreeFlowSpace p C D 0)
 (hu: (u, t) ∈ jetFlowAnalyticPolydisc C H j ε)
 (hv: (v, t) ∈ jetFlowAnalyticPolydisc C H j ε):
 ∀ h (hh: h ≤ j + 1),
 ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (u, t) -
 jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (v, t)‖ ≤
 jetFlowDecay ^ h * ‖u - v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_initial_lipschitz`

```lean
theorem jetKernelFiniteHistoryMap_initial_lipschitz
 (x y: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
 (hx: x ∈ jetFlowAnalyticPolydisc C H j ε)
 (hy: y ∈ jetFlowAnalyticPolydisc C H j ε) (hxy: x.2 = y.2):
 ‖jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl x -
 jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl y‖ ≤
 jetFlowDecay ^ (j + 1) * ‖x.1 - y.1‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
