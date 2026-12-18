-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryJetControl
import Mathlib.Tactic

/-! # Exact first and second variations of the finite canonical flow

Theorem 5.17 [`thm:conditional-renormalized-trees`]. These recurrences retain
the full joint Hessian and the single constant-one scale conversion.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Select the seven local coordinates at one history scale. -/
@[expose] noncomputable def jetFlowLocalSelector
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (j : ℕ) (a : Fin (j + 1)) :
    JetFlowVariables E j →L[ℂ] JetFlowLocalVector :=
  (ContinuousLinearMap.fst ℂ JetFlowLocalVector ℂ).comp
    ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℂ E _))

/-- Select the normalization increment at one history scale. -/
@[expose] noncomputable def jetFlowNormalizationSelector
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (j : ℕ) (a : Fin (j + 1)) :
    JetFlowVariables E j →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ JetFlowLocalVector ℂ).comp
    ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℂ E _))

/-- Both selectors vanish away from the marked scale and recover the
entire marked local/normalization vector at its own scale. -/
theorem jetFlowSelectors_scaleDirection
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (j : ℕ)
    (a k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ) :
    (jetFlowLocalSelector E j a (jetFlowScaleDirection k v),
      jetFlowNormalizationSelector E j a (jetFlowScaleDirection k v)) =
        if a = k then v else 0 := by
  change (Pi.single k v : Fin (j + 1) → JetFlowLocalVector × ℂ) a = _
  by_cases ha : a = k
  · subst a; simp
  · simp [Pi.single_apply, ha, Ne.symm ha]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

set_option backward.isDefEq.respectTransparency false in
/-- A successor is the actual joint step composed with the trajectory
and its affine local and linear normalization selectors. -/
theorem jetKernelFiniteHistoryMap_succ_function (h : ℕ) (hh : h ≤ j) :
    let E₀ := JetKernelTreeFlowSpace p C D 0
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
    let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
    jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega) =
      e ∘ (fun x => T ((jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x,
        jetFlowLocalEncode (H.localCoefficients h) + jetFlowLocalSelector E₀ j a x),
          jetFlowNormalizationSelector E₀ j a x)) := by
  dsimp only
  funext x
  rw [jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hh x]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact first-variation recursion in any full input direction. -/
theorem jetKernelFiniteHistoryMap_fderiv_step_of_control
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (h : ℕ) (hh : h ≤ j)
    (v : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) :
    let E₀ := JetKernelTreeFlowSpace p C D 0
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
    let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
    fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega)) (I₀, 0) v =
      e (fderiv ℂ T (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)
        ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)) (I₀, 0) v,
          jetFlowLocalSelector E₀ j a v), jetFlowNormalizationSelector E₀ j a v)) := by
  dsimp only
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩
  have hP : P (I₀, 0) = 0 := rfl
  have hR : R (I₀, 0) = 0 := rfl
  rw [jetKernelFiniteHistoryMap_succ_function C bounds g D H j S hd htrim h hh,
    jetFderiv_isometry_comp_apply]
  rw [jetFderiv_joint_history_step _ P R _ _ _ v (ctl.trajectory_analytic h (by omega))
    (by simpa only [jetKernelHistoryStagePoint, hP, hR, add_zero] using ctl.step_analytic h hh)]
  simp only [jetKernelHistoryStagePoint, hP, hR, add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact two-term second-variation recursion, before taking norms. -/
theorem jetKernelFiniteHistoryMap_secondDerivative_step_of_control
    (I₀ : JetKernelTreeFlowSpace p C D 0)
    (ctl : JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
    (h : ℕ) (hh : h ≤ j)
    (v w : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) :
    let E₀ := JetKernelTreeFlowSpace p C D 0
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh
    let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
    fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega))) (I₀, 0) v w =
      e (fderiv ℂ T x ((fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)))
          (I₀, 0) v w, 0), 0) + fderiv ℂ (fderiv ℂ T) x
        ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)) (I₀, 0) v,
          jetFlowLocalSelector E₀ j a v), jetFlowNormalizationSelector E₀ j a v)
        ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)) (I₀, 0) w,
          jetFlowLocalSelector E₀ j a w), jetFlowNormalizationSelector E₀ j a w)) := by
  dsimp only
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j ⟨h, by omega⟩
  have hP : P (I₀, 0) = 0 := rfl
  have hR : R (I₀, 0) = 0 := rfl
  rw [jetKernelFiniteHistoryMap_succ_function C bounds g D H j S hd htrim h hh,
    jetSecondDerivative_isometry_comp_apply]
  rw [jetSecondDerivative_joint_history_step _ P R _ _ _ v w (ctl.trajectory_analytic h (by omega))
    (by simpa only [jetKernelHistoryStagePoint, hP, hR, add_zero] using ctl.step_analytic h hh)]
  simp only [jetKernelHistoryStagePoint, hP, hR, add_zero]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowSelectors_scaleDirection`

```lean
theorem jetFlowSelectors_scaleDirection
 (E: Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (j: ℕ)
 (a k: Fin (j + 1)) (v: JetFlowLocalVector × ℂ):
 (jetFlowLocalSelector E j a (jetFlowScaleDirection k v),
 jetFlowNormalizationSelector E j a (jetFlowScaleDirection k v)) =
 if a = k then v else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_succ_function`

```lean
theorem jetKernelFiniteHistoryMap_succ_function (h: ℕ) (hh: h ≤ j):
 let E₀ := JetKernelTreeFlowSpace p C D 0
 let a: Fin (j + 1) := ⟨h, by omega⟩
 let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
 let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
 jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega) =
 e ∘ (fun x => T ((jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x,
 jetFlowLocalEncode (H.localCoefficients h) + jetFlowLocalSelector E₀ j a x),
 jetFlowNormalizationSelector E₀ j a x))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_fderiv_step_of_control`

```lean
theorem jetKernelFiniteHistoryMap_fderiv_step_of_control
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (h: ℕ) (hh: h ≤ j)
 (v: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j):
 let E₀ := JetKernelTreeFlowSpace p C D 0
 let a: Fin (j + 1) := ⟨h, by omega⟩
 let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
 let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
 fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega)) (I₀, 0) v =
 e (fderiv ℂ T (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)
 ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)) (I₀, 0) v,
 jetFlowLocalSelector E₀ j a v), jetFlowNormalizationSelector E₀ j a v))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_secondDerivative_step_of_control`

```lean
theorem jetKernelFiniteHistoryMap_secondDerivative_step_of_control
 (I₀ : JetKernelTreeFlowSpace p C D 0)
 (ctl: JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀)
 (h: ℕ) (hh: h ≤ j)
 (v w: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j):
 let E₀ := JetKernelTreeFlowSpace p C D 0
 let a: Fin (j + 1) := ⟨h, by omega⟩
 let T := jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
 let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh
 let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
 fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega))) (I₀, 0) v w =
 e (fderiv ℂ T x ((fderiv ℂ (fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)))
 (I₀, 0) v w, 0), 0) + fderiv ℂ (fderiv ℂ T) x
 ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)) (I₀, 0) v,
 jetFlowLocalSelector E₀ j a v), jetFlowNormalizationSelector E₀ j a v)
 ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega)) (I₀, 0) w,
 jetFlowLocalSelector E₀ j a w), jetFlowNormalizationSelector E₀ j a w))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
