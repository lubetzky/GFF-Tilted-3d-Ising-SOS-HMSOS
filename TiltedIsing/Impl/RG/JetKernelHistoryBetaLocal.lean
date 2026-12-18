-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryBetaBounds
import Mathlib.Tactic

/-! # Sharp beta local-direction memory

 Earlier local insertions propagate through
the irrelevant state. Only the final scale retains the unary local term.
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

variable (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

include bounds

set_option backward.isDefEq.respectTransparency false in
/-- The exact local beta derivative bound, with a unary remainder only
when the marked scale is the final beta scale. -/
theorem jetKernelFiniteHistoryBetaMap_fderiv_local_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (k : Fin (j + 1)) (M : JetFlowLocalVector) :
    let Q := jetKernelTreeFlowNormParameters C D k
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)
    ‖fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0)
      (jetFlowScaleDirection k (M, 0))‖ ≤
        jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) *
          ‖jetKernelFlowInputChart p Q x.1‖ * ‖jetKernelLocalInput p Q M‖ +
            if k.val = j then C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc * ‖M‖ else 0 := by
  dsimp only
  let a : Fin (j + 1) := ⟨j, by omega⟩
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a
  let J := jetKernelHistoryMarkedFirst C g D H j S hd htrim I₀ k (M, 0) j (by omega)
  let N (h : ℕ) (hh : h ≤ j) := ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
    (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖
  let m := ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D k) M‖
  let L := C.CL * C.ρ⁻¹ ^ 2
  let lam := C.c₁ / C.cΓ
  let Cs := jetKernelSelfConstant C.cΓ C.ρ
  have hCs0 : 0 ≤ Cs := by
    have hs : 0 ≤ jetKernelOneStepSelfConstant := by
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      linarith
    dsimp [Cs]; unfold jetKernelSelfConstant; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity [C.CL_pos]
  have hlam : 0 ≤ lam := (div_pos C.c₁_pos C.cΓ_pos).le
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hcR : 0 < C.cR := lt_of_lt_of_le (by norm_num) bounds.cR_ge_one
  have ctl := jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ
  have he := jetKernelFiniteHistoryBetaMap_fderiv_step C bounds g D H j S hd htrim hread I₀ hI hlocal hζ
    (jetFlowScaleDirection k (M, 0))
  have hsel := jetFlowSelectors_scaleDirection (JetKernelTreeFlowSpace p C D 0) j a k (M, 0)
  by_cases hk : k.val = j
  · have ha : a = k := Fin.ext hk.symm
    rw [if_pos ha] at hsel
    have hp : P (jetFlowScaleDirection k (M, 0)) = M := congrArg Prod.fst hsel
    have hr : R (jetFlowScaleDirection k (M, 0)) = 0 := congrArg Prod.snd hsel
    have hz : J = 0 := (jetKernelHistoryMarkedFirst_bound_of_control C bounds g D H j S hd htrim I₀ ctl k (M, 0) j (by omega)).1 (by omega)
    rw [he]
    change ‖fderiv ℂ _ _ ((J, P (jetFlowScaleDirection k (M, 0))), R (jetFlowScaleDirection k (M, 0)))‖ ≤ _
    rw [hz, hp, hr]
    apply (jetKernelHistoryStagePoint_beta_derivative_bound C bounds g D H j S hd htrim hread I₀ hI hlocal hζ 0 M).trans
    have hinput : ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D j) (0, M)‖ =
        ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D j) M‖ := by
      simp only [jetKernelFlowInputChart, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
    rw [hinput, if_pos hk, show j - k.val = 0 by omega, pow_zero]
    have hm := jetKernelLocalInput_norm_le p (jetKernelTreeFlowNormParameters C D j) M
    have hCs : 0 ≤ L * Cs := mul_nonneg hL hCs0
    have hNk : N j le_rfl = N k (by omega) := by simp only [N, m, hk]
    have hmk : ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D j) M‖ = m := by
      dsimp only [m]
      rw [hk]
    change L * (Cs + 4 * lam * N j le_rfl) * _ ≤ _
    rw [hmk, hNk]
    have hmm : m ≤ C.CLoc * ‖M‖ := by
      simpa only [m, jetKernelTreeFlowNormParameters, JetFlowConstants.CLoc] using
        jetKernelLocalInput_norm_le p (jetKernelTreeFlowNormParameters C D k) M
    have ht := mul_le_mul_of_nonneg_left hmm hCs
    change L * (Cs + 4 * lam * N k (by omega)) * m ≤
      1 * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) * N k (by omega) * m +
        C.CL * C.ρ⁻¹ ^ 2 * Cs * C.CLoc * ‖M‖
    dsimp only [L, lam] at ht ⊢
    nlinarith only [ht]
  · have ha : a ≠ k := by intro heq; exact hk (congrArg Fin.val heq).symm
    rw [if_neg ha] at hsel
    have hp : P (jetFlowScaleDirection k (M, 0)) = 0 := congrArg Prod.fst hsel
    have hr : R (jetFlowScaleDirection k (M, 0)) = 0 := congrArg Prod.snd hsel
    rw [he]
    change ‖fderiv ℂ _ _ ((J, P (jetFlowScaleDirection k (M, 0))), R (jetFlowScaleDirection k (M, 0)))‖ ≤ _
    rw [hp, hr]
    apply (jetKernelHistoryStagePoint_beta_derivative_bound C bounds g D H j S hd htrim hread I₀ hI hlocal hζ J 0).trans
    rw [jetKernelFlowInputChart_irrelevant_norm, if_neg hk, add_zero]
    have hJ := jetKernelHistoryMarkedFirst_local_bound_of_insertion C bounds g D H j S hd htrim I₀ ctl k M _
      (jetKernelHistoryStagePoint_local_derivative_bound C bounds g D H j S hd htrim I₀ hI hlocal hζ k (by omega) M)
      j (by omega) (by omega)
    have hrate := jetFlowConstants_derivative_rate_le C (N j le_rfl)
      (jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ j le_rfl)
    have hr' : (Cs + 4 * lam * N j le_rfl) * C.cR ≤ jetFlowDecay := by
      have hcarry : 0 ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      dsimp only [Cs, lam] at hrate ⊢
      nlinarith only [hrate, hcarry]
    have hnon : 0 ≤ L * (Cs + 4 * lam * N j le_rfl) := by
      exact mul_nonneg hL (add_nonneg hCs0 (by dsimp only [N]; positivity))
    apply (mul_le_mul_of_nonneg_left hJ hnon).trans
    change L * (Cs + 4 * lam * N j le_rfl) *
      (jetFlowDecay ^ (j - k.val - 1) * (C.cR * (4 * lam * N k (by omega)) * m)) ≤ _
    calc
      _ = L * ((Cs + 4 * lam * N j le_rfl) * C.cR) *
          jetFlowDecay ^ (j - k.val - 1) * (4 * lam * N k (by omega) * m) := by ring
      _ ≤ L * jetFlowDecay * jetFlowDecay ^ (j - k.val - 1) * (4 * lam * N k (by omega) * m) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hL) (pow_nonneg hq _))
          (by dsimp only [N, m]; positivity)
      _ = _ := by
        have hp : jetFlowDecay ^ (j - k.val) = jetFlowDecay ^ (j - k.val - 1) * jetFlowDecay := by
          conv_lhs => rw [show j - k.val = (j - k.val - 1) + 1 by omega]
          rw [pow_succ]
        rw [hp]
        dsimp only [L, lam, N, m]
        ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryBetaMap_fderiv_local_bound`

```lean
theorem jetKernelFiniteHistoryBetaMap_fderiv_local_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (k: Fin (j + 1)) (M: JetFlowLocalVector):
 let Q := jetKernelTreeFlowNormParameters C D k
 let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)
 ‖fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0)
 (jetFlowScaleDirection k (M, 0))‖ ≤
 jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) *
 ‖jetKernelFlowInputChart p Q x.1‖ * ‖jetKernelLocalInput p Q M‖ +
 if k.val = j then C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc * ‖M‖ else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
