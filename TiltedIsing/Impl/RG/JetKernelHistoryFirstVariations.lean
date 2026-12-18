-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryVariations
import Mathlib.Tactic

/-! # First marked variations on every scale

Theorem 5.17 [`thm:conditional-renormalized-trees`]. A history mark is absent
before its own scale, is inserted once, and subsequently pays the sharp
irrelevant derivative contraction at every scale.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A uniform constant for the two first variations in the Hessian term. -/
@[expose] noncomputable def JetFlowConstants.calculusMarkConstant (C : JetFlowConstants) : ℝ :=
  (C.calculusFirstConstant + 1) / jetFlowDecay

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

/-- The actual marked first derivative of the finite trajectory. -/
@[expose] noncomputable def jetKernelHistoryMarkedFirst
    (I₀ : JetKernelTreeFlowSpace p C D 0) (k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ)
    (h : ℕ) (hh : h ≤ j + 1) : JetKernelTreeFlowSpace p C D h :=
  fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I₀, 0) (jetFlowScaleDirection k v)

set_option backward.isDefEq.respectTransparency false in
/-- Causality and the uniform first marked bound, including every local
and normalization direction at the marked scale. -/
theorem jetKernelHistoryMarkedFirst_bound_of_control
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ) :
    ∀ h (hh : h ≤ j + 1),
      (h ≤ k.val → jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h hh = 0) ∧
      (k.val < h → ‖jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h hh‖ ≤
        C.calculusFirstConstant * jetFlowDecay ^ (h - k.val - 1) * ‖v‖) := by
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  intro h
  induction h with
  | zero =>
    intro hh
    constructor
    · intro hk
      change fderiv ℂ (ContinuousLinearMap.fst ℂ (JetKernelTreeFlowSpace p C D 0)
        (Fin (j + 1) → JetFlowLocalVector × ℂ)) (I₀, 0) (jetFlowScaleDirection k v) = 0
      rw [ContinuousLinearMap.fderiv]
      rfl
    · intro hk; omega
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let T := jetKernelControlledJointStep C bounds (g h) D h (S h hj) (hd h hj) (H.normalization h)
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hj
    let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
    let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a
    let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a
    have he := jetKernelFiniteHistoryMap_fderiv_step_of_control C bounds g D H j S hd htrim I₀ ctl h hj
      (jetFlowScaleDirection k v)
    change jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v (h + 1) hh =
      e (fderiv ℂ T x ((jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h (by omega),
        P (jetFlowScaleDirection k v)), R (jetFlowScaleDirection k v))) at he
    have hsel := jetFlowSelectors_scaleDirection (JetKernelTreeFlowSpace p C D 0) j a k v
    constructor
    · intro hk
      have ha : a ≠ k := by intro heq; have hv := congrArg Fin.val heq; dsimp [a] at hv; omega
      rw [if_neg ha] at hsel
      have hP : P (jetFlowScaleDirection k v) = 0 := congrArg Prod.fst hsel
      have hR : R (jetFlowScaleDirection k v) = 0 := congrArg Prod.snd hsel
      have hz := (ih (by omega)).1 (by omega)
      rw [he, hz, hP, hR]
      change e ((fderiv ℂ T x) 0) = 0
      rw [map_zero, map_zero]
    · intro hk
      by_cases heq : h = k.val
      · have ha : a = k := Fin.ext heq
        rw [if_pos ha] at hsel
        have hP : P (jetFlowScaleDirection k v) = v.1 := congrArg Prod.fst hsel
        have hR : R (jetFlowScaleDirection k v) = v.2 := congrArg Prod.snd hsel
        have hz := (ih (by omega)).1 (by omega)
        have hn : ‖(((0 : JetKernelTreeFlowSpace p C D h), v.1), v.2)‖ = ‖v‖ := by
          simp only [Prod.norm_def, norm_zero]
          change max (max 0 ‖v.1‖) ‖v.2‖ = max ‖v.1‖ ‖v.2‖
          rw [max_eq_right (norm_nonneg _)]
        rw [he, e.norm_map, hz, hP, hR, show h + 1 - k.val - 1 = 0 by omega, pow_zero, mul_one]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [hn]; exact mul_le_mul_of_nonneg_right (ctl.step_first_bound h hj) (norm_nonneg v))
      · have ha : a ≠ k := by intro hh'; exact heq (congrArg Fin.val hh')
        rw [if_neg ha] at hsel
        have hP : P (jetFlowScaleDirection k v) = 0 := congrArg Prod.fst hsel
        have hR : R (jetFlowScaleDirection k v) = 0 := congrArg Prod.snd hsel
        rw [he, e.norm_map, hP, hR]
        apply (ctl.step_irrelevant_bound h hj _).trans
        apply (mul_le_mul_of_nonneg_left ((ih (by omega)).2 (by omega)) hq).trans_eq
        rw [show h + 1 - k.val - 1 = (h - k.val - 1) + 1 by omega, pow_succ]
        ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryMarkedFirst_bound_of_control`

```lean
theorem jetKernelHistoryMarkedFirst_bound_of_control
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (k: Fin (j + 1)) (v: JetFlowLocalVector × ℂ):
 ∀ h (hh: h ≤ j + 1),
 (h ≤ k.val → jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h hh = 0) ∧
 (k.val < h → ‖jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k v h hh‖ ≤
 C.calculusFirstConstant * jetFlowDecay ^ (h - k.val - 1) * ‖v‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
