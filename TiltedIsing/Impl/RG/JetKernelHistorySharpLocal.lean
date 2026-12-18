-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelHistoryLocalVariations
import Mathlib.Tactic

/-! # The sharp local insertion on the actual finite flow

 This connects the small-input joint local
derivative estimate to its geometrically propagated trajectory.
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

/-- The actual stage input retains the uniform input radius. -/
theorem jetKernelHistoryStagePoint_input_norm_le
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (h : ℕ) (hh : h ≤ j) :
    ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ ≤ C.inputRadius := by
  have hctl := jetKernelFiniteHistoryMap_admissible_point C bounds g D H j S hd htrim I₀ hI hlocal hζ
  let Q := jetKernelTreeFlowNormParameters C D h
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) (I₀, 0)
  have he : (jetKernelFlowInputChart p Q (I, jetFlowLocalEncode (H.localCoefficients h))).val =
      (JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
        (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I₀.val h) := by
    rw [jetKernelFlowInputChart_kernel, show I.val = _ from (hctl.2 h (by omega)).1]
    apply JetKernel.ext_value
    funext n a z
    exact add_comm _ _
  have hb := hctl.1 h hh
  rw [← he] at hb
  change (jetKernelFlowInputChart p Q (I, jetFlowLocalEncode (H.localCoefficients h))).val.normAt Q.κ Q.ρ Q.s ≤ _ at hb
  rw [jetKernelFiniteInputSpace_norm_eq Q] at hb
  have hn : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [Q, I, jetKernelHistoryStagePoint, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal hn] using ht

set_option backward.isDefEq.respectTransparency false in
/-- The exact one-time sharp local insertion bound on the actual stage. -/
theorem jetKernelHistoryStagePoint_local_derivative_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (h : ℕ) (hh : h ≤ j) (M : JetFlowLocalVector) :
    let Q := jetKernelTreeFlowNormParameters C D h
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh
    ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
      x ((0, M), 0)‖ ≤
        C.cR * (4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖) * ‖jetKernelLocalInput p Q M‖ := by
  dsimp only
  let Q := jetKernelTreeFlowNormParameters C D h
  have hN := jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ h hh
  have hz : ‖H.normalization h + (0 : ℂ) - 1‖ < 1 / 96 := by
    rw [add_zero]; exact (hζ h hh).trans_lt (by linarith [bounds.radius_le])
  have hr : (2 * ‖H.normalization h + (0 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / Q.ρ) ≤ 1 := by
    have hr := jetSharp_normalization_reserve (H.normalization h + 0) hz.le
    dsimp [Q, jetKernelTreeFlowNormParameters]
    linarith [C.gram_reserve]
  have hcR : 0 < C.cR := lt_of_lt_of_le (by norm_num) bounds.cR_ge_one
  have hs : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ < 1 :=
    (mul_le_mul_of_nonneg_left hN (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one)
  exact (S h hh).jointHistoryStep_fderiv_local_norm_le Q C.κ_pos D (h + 1) (hd h hh)
    C.gram_reserve C.cR hcR (by simpa only [Q, jetKernelTreeFlowNormParameters, jetKernelHalfNormParameters,
      infraredScale_succ] using htrim h hh) (H.normalization h) 0 hz hr
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1.1
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1.2 hs M

/-- All-scale sharp local-direction derivative with both the absent
carry and local self-contraction already removed at the insertion scale. -/
theorem jetKernelFiniteHistoryMap_fderiv_local_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (k : Fin (j + 1)) (M : JetFlowLocalVector) :
    let Q := jetKernelTreeFlowNormParameters C D k
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)
    ‖fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl)
      (I₀, 0) (jetFlowScaleDirection k (M, 0))‖ ≤
        jetFlowDecay ^ (j - k.val) *
          (C.cR * (4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖) * ‖jetKernelLocalInput p Q M‖) := by
  have ht := jetKernelHistoryMarkedFirst_local_bound_of_insertion C bounds g D H j S hd htrim I₀
    (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ) k M _
    (jetKernelHistoryStagePoint_local_derivative_bound C bounds g D H j S hd htrim I₀ hI hlocal hζ k (by omega) M)
    (j + 1) le_rfl (by omega)
  simpa only [jetKernelHistoryMarkedFirst, show j + 1 - k.val - 1 = j - k.val by omega] using ht

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryStagePoint_input_norm_le`

```lean
theorem jetKernelHistoryStagePoint_input_norm_le
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (h: ℕ) (hh: h ≤ j):
 ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ ≤ C.inputRadius
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelHistoryStagePoint_local_derivative_bound`

```lean
theorem jetKernelHistoryStagePoint_local_derivative_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (h: ℕ) (hh: h ≤ j) (M: JetFlowLocalVector):
 let Q := jetKernelTreeFlowNormParameters C D h
 let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh
 ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
 x ((0, M), 0)‖ ≤
 C.cR * (4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖) * ‖jetKernelLocalInput p Q M‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_fderiv_local_bound`

```lean
theorem jetKernelFiniteHistoryMap_fderiv_local_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (k: Fin (j + 1)) (M: JetFlowLocalVector):
 let Q := jetKernelTreeFlowNormParameters C D k
 let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)
 ‖fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl)
 (I₀, 0) (jetFlowScaleDirection k (M, 0))‖ ≤
 jetFlowDecay ^ (j - k.val) *
 (C.cR * (4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖) * ‖jetKernelLocalInput p Q M‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
