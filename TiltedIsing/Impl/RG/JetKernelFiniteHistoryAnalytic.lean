-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryIdentification
import Mathlib.Tactic

/-! # Analyticity along the actual finite flow

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The whole finite trajectory
is analytic by composition of the genuine one-step maps. Its domains
are checked against norms of the actual recursively evaluated kernels.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

set_option backward.isDefEq.respectTransparency false in
/-- Joint analyticity in the independently variable initial kernel,
every local coordinate and every normalization ratio of a finite flow. -/
theorem jetKernelFiniteHistoryMap_analyticAt_of_input_bound
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) (N : ℝ) (hN : 0 ≤ N)
    (hsmall : (C.c₁ / C.cΓ) * N < 1)
    (hζ : ∀ h : Fin (j + 1), ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96)
    (hinput : ∀ h, h ≤ j →
      ((JetKernel.localize p (infraredScale D h)
        ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
            x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal N) :
    ∀ h (hh : h ≤ j + 1),
      AnalyticAt ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) x := by
  have hmodel := jetKernelFiniteHistoryMap_kernel_of_input_bound C g D H j S hd htrim
    x N hN hsmall.le hζ hinput
  intro h
  induction h with
  | zero => intro hh; exact (ContinuousLinearMap.fst ℂ _ _).analyticAt x
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let Q := jetKernelTreeFlowNormParameters C D h
    let I := jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x
    let l := jetFlowLocalEncode (H.localCoefficients h) + (x.2 a).1
    have hl : jetFlowLocalDecode l = (jetFlowHistoryAdd H j x.2).localCoefficients h := by
      simp only [jetFlowHistoryAdd, dif_pos (show h < j + 1 by omega)]
      rfl
    have hVe : (jetKernelFlowInputChart p Q (I, l)).val =
        (JetKernel.localize p (infraredScale D h)
          ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
            (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
              x.1.val h) := by
      rw [jetKernelFlowInputChart_kernel, hl, show I.val = _ from hmodel h (by omega)]
      apply JetKernel.ext_value
      funext n b y
      exact add_comm _ _
    have hV : ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ N := by
      have hb := hinput h hj
      rw [← hVe] at hb
      change (jetKernelFlowInputChart p Q (I, l)).val.normAt Q.κ Q.ρ Q.s ≤ _ at hb
      rw [jetKernelFiniteInputSpace_norm_eq Q] at hb
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hN] using ht
    have hVlt : ‖jetKernelFlowInputChart p Q (I, l)‖ < (C.c₁ / C.cΓ)⁻¹ := by
      rw [← one_div]
      apply (lt_div_iff₀ (div_pos C.c₁_pos C.cΓ_pos)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hV (div_pos C.c₁_pos C.cΓ_pos).le, hsmall]
    let ev : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j →L[ℂ]
        JetFlowLocalVector × ℂ :=
      (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℂ _ _)
    have heva := ev.analyticAt x
    have hla : AnalyticAt ℂ
        (fun z : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j =>
          jetFlowLocalEncode (H.localCoefficients h) + (ev z).1) x := analyticAt_const.add
      (((ContinuousLinearMap.fst ℂ JetFlowLocalVector ℂ).analyticAt (ev x)).comp heva)
    have hηa := ((ContinuousLinearMap.snd ℂ JetFlowLocalVector ℂ).analyticAt (ev x)).comp heva
    have hia := ih (by omega)
    have hsa := jetKernelFiniteHistoryStep_analyticAt C g D H j S hd htrim h hj
      ((I, l), (x.2 a).2) (hζ a) hVlt
    exact hsa.comp_of_eq ((hia.prod hla).prod hηa) rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryMap_analyticAt_of_input_bound`

```lean
theorem jetKernelFiniteHistoryMap_analyticAt_of_input_bound
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) (N: ℝ) (hN: 0 ≤ N)
 (hsmall: (C.c₁ / C.cΓ) * N < 1)
 (hζ : ∀ h: Fin (j + 1), ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96)
 (hinput: ∀ h, h ≤ j →
 ((JetKernel.localize p (infraredScale D h)
 ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
 (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
 x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal N):
 ∀ h (hh: h ≤ j + 1),
 AnalyticAt ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
