-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryStep
import Mathlib.Tactic

/-! # Identification of the finite analytic composition with the canonical recursion

Theorem 5.17 [`thm:conditional-renormalized-trees`]. A full-input bound gives
the domain of the concrete one-step series. The conclusion is an exact
signed-kernel identity for the entire finite trajectory.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Canonical integration at one scale depends only on that scale's
pairing datum. Keeping this equality explicit avoids unfolding the
entire contraction series during the trajectory identification. -/
theorem jetKernelCanonicalIntegration_at
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun _ => g h)).integration h V =
      (jetKernelCanonicalIntegration g).integration h V := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

set_option backward.isDefEq.respectTransparency false in
/-- One scale of the finite-composition identification, with its previous
signed-kernel identity supplied by the induction. -/
theorem jetKernelFiniteHistoryMap_succ_kernel_of_input_bound
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) (N : ℝ) (hN : 0 ≤ N)
    (hsmall : (C.c₁ / C.cΓ) * N ≤ 1)
    (hζ : ∀ h : Fin (j + 1), ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96)
    (hinput : ∀ h, h ≤ j →
      ((JetKernel.localize p (infraredScale D h)
        ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
            x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal N)
    (h : ℕ) (hj : h ≤ j)
    (hprev : (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x).val =
      jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val h) :
    (jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega) x).val =
      jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val (h + 1) := by
  have hh : h + 1 ≤ j + 1 := by omega
  let a : Fin (j + 1) := ⟨h, by omega⟩
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x
  let l := jetFlowLocalEncode (H.localCoefficients h) + (x.2 a).1
  let Q := jetKernelTreeFlowNormParameters C D h
  have hl : jetFlowLocalDecode l = (jetFlowHistoryAdd H j x.2).localCoefficients h := by
    simp only [jetFlowHistoryAdd, dif_pos (show h < j + 1 by omega)]
    rfl
  have hz : (jetFlowHistoryAdd H j x.2).normalization h = H.normalization h + (x.2 a).2 := by
    simp only [jetFlowHistoryAdd, dif_pos (show h < j + 1 by omega)]
    rfl
  have hVe : (jetKernelFlowInputChart p Q (I, l)).val =
      (JetKernel.localize p (infraredScale D h)
        ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
            x.1.val h) := by
    rw [jetKernelFlowInputChart_kernel, hl, show I.val = _ from hprev]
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
  have hs : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hV (div_pos C.c₁_pos C.cΓ_pos).le).trans hsmall
  have he := jetKernelFiniteHistoryStepCore_kernel C g D H j S hd htrim h hj
    ((I, l), (x.2 a).2) (hζ a) hs
  rw [jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hj x,
    jetKernelFiniteHistoryStep_val C g D H j S hd htrim h hj]
  rw [he, hl, show I.val = _ from hprev]
  change _ = (((jetKernelCanonicalIntegration g).integration h
    ((JetKernel.localize p (infraredScale D h)
      ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
        (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
          x.1.val h))).normalize ((jetFlowHistoryAdd H j x.2).normalization h)).trim D (h + 1)
  rw [hz]
  exact congrArg (fun K : JetKernel p => (K.normalize (H.normalization h + (x.2 a).2)).trim D (h + 1))
    (jetKernelCanonicalIntegration_at g h _)

set_option backward.isDefEq.respectTransparency false in
/-- The finite composition represents the actual independent-input
recursion at every scale controlled by the history. -/
theorem jetKernelFiniteHistoryMap_kernel_of_input_bound
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) (N : ℝ) (hN : 0 ≤ N)
    (hsmall : (C.c₁ / C.cΓ) * N ≤ 1)
    (hζ : ∀ h : Fin (j + 1), ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96)
    (hinput : ∀ h, h ≤ j →
      ((JetKernel.localize p (infraredScale D h)
        ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
            x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal N) :
    ∀ h (hh : h ≤ j + 1),
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val =
        jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
          x.1.val h := by
  intro h
  induction h with
  | zero => intro hh; rfl
  | succ h ih =>
    intro hh
    exact jetKernelFiniteHistoryMap_succ_kernel_of_input_bound C g D H j S hd htrim
      x N hN hsmall hζ hinput h (by omega) (ih (by omega))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelCanonicalIntegration_at`

```lean
theorem jetKernelCanonicalIntegration_at
 {p: Fin 2 → ℝ × ℝ} (g: ℕ → JetKernelOneStepPairingData p) (h: ℕ)
 (V: JetKernel p):
 (jetKernelCanonicalIntegration (fun _ => g h)).integration h V =
 (jetKernelCanonicalIntegration g).integration h V
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_succ_kernel_of_input_bound`

```lean
theorem jetKernelFiniteHistoryMap_succ_kernel_of_input_bound
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) (N: ℝ) (hN: 0 ≤ N)
 (hsmall: (C.c₁ / C.cΓ) * N ≤ 1)
 (hζ : ∀ h: Fin (j + 1), ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96)
 (hinput: ∀ h, h ≤ j →
 ((JetKernel.localize p (infraredScale D h)
 ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
 (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
 x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal N)
 (h: ℕ) (hj: h ≤ j)
 (hprev: (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x).val =
 jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val h):
 (jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega) x).val =
 jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val (h + 1)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_kernel_of_input_bound`

```lean
theorem jetKernelFiniteHistoryMap_kernel_of_input_bound
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) (N: ℝ) (hN: 0 ≤ N)
 (hsmall: (C.c₁ / C.cΓ) * N ≤ 1)
 (hζ : ∀ h: Fin (j + 1), ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96)
 (hinput: ∀ h, h ≤ j →
 ((JetKernel.localize p (infraredScale D h)
 ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
 (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
 x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal N):
 ∀ h (hh: h ≤ j + 1),
 (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val =
 jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
 x.1.val h
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
