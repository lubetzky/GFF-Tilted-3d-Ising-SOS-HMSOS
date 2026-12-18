-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelHistorySharpLocal
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryBetaIdentification
import Mathlib.Tactic

/-! # Exact flow semantics near a closed prescribed history

 The analytic chart maps represent the actual
recursion on a neighborhood, including boundary histories.
-/

public section
open Classical Filter
open scoped Topology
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

/-- The actual joint domain, tested on the finite chart trajectory. -/
@[expose] noncomputable def jetKernelFiniteHistoryDomain
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) : Prop :=
  ∀ h : Fin (j + 1),
    (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x,
        jetFlowLocalEncode (H.localCoefficients h) + (x.2 h).1)‖ < 1 ∧
      ‖H.normalization h + (x.2 h).2 - 1‖ < 1 / 96

include bounds

/-- Every closed admissible point has a genuine neighborhood of valid
joint steps; no open source-history premise is added. -/
theorem jetKernelFiniteHistoryDomain_eventually
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    ∀ᶠ x in 𝓝 (I₀, 0), jetKernelFiniteHistoryDomain C g D H j S hd htrim x := by
  apply Filter.eventually_all.mpr
  intro h
  have hFa := (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ).trajectory_analytic h (by omega)
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j h
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j h
  have hin : ContinuousAt (fun x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j =>
      (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
        (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x,
          jetFlowLocalEncode (H.localCoefficients h) + P x)‖) (I₀, 0) := by
    have hfc := hFa.continuousAt
    fun_prop
  have hz : ContinuousAt (fun x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j =>
      ‖H.normalization h + R x - 1‖) (I₀, 0) := by fun_prop
  have hp0 : P (I₀, 0) = 0 := rfl
  have hr0 : R (I₀, 0) = 0 := rfl
  have hn := jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ h (by omega)
  have hsmall : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) (I₀, 0),
        jetFlowLocalEncode (H.localCoefficients h) + P (I₀, 0))‖ < 1 := by
    rw [hp0, add_zero]
    exact (mul_le_mul_of_nonneg_left hn (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one)
  have hz0 : ‖H.normalization h + R (I₀, 0) - 1‖ < 1 / 96 := by
    rw [hr0, add_zero]
    exact (hζ h (by omega)).trans_lt (by linarith [bounds.radius_le])
  exact (hin.eventually_lt_const hsmall).and (hz.eventually_lt_const hz0)

omit bounds in
set_option backward.isDefEq.respectTransparency false in
/-- On the joint domain the analytic finite trajectory is exactly the
canonical flow at every scale. -/
theorem jetKernelFiniteHistoryMap_kernel_of_domain
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
    (hx : jetKernelFiniteHistoryDomain C g D H j S hd htrim x) :
    ∀ h (hh : h ≤ j + 1),
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val =
        jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val h := by
  intro h
  induction h with
  | zero => intro hh; rfl
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    let a : Fin (j + 1) := ⟨h, by omega⟩
    let I := jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x
    let l := jetFlowLocalEncode (H.localCoefficients h) + (x.2 a).1
    have hl : jetFlowLocalDecode l = (jetFlowHistoryAdd H j x.2).localCoefficients h := by
      simp only [jetFlowHistoryAdd, dite_eq_left (show h < j + 1 by omega)]
      rfl
    have hz : (jetFlowHistoryAdd H j x.2).normalization h = H.normalization h + (x.2 a).2 := by
      simp only [jetFlowHistoryAdd, dite_eq_left (show h < j + 1 by omega)]
      rfl
    have he := jetKernelFiniteHistoryStepCore_kernel C g D H j S hd htrim h hj
      ((I, l), (x.2 a).2) (hx a).2 (hx a).1.le
    rw [jetKernelFiniteHistoryMap_succ C g D H j S hd htrim h hj x,
      jetKernelFiniteHistoryStep_val C g D H j S hd htrim h hj]
    rw [he, hl, show I.val = _ from ih (by omega)]
    change _ = (((jetKernelCanonicalIntegration g).integration h
      ((JetKernel.localize p (infraredScale D h)
        ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
            x.1.val h))).normalize ((jetFlowHistoryAdd H j x.2).normalization h)).trim D (h + 1)
    rw [hz]
    exact congrArg (fun K : JetKernel p => (K.normalize (H.normalization h + (x.2 a).2)).trim D (h + 1))
      (jetKernelCanonicalIntegration_at g h _)

omit bounds in
/-- Exact beta semantics everywhere in the finite joint domain. -/
theorem jetKernelFiniteHistoryBetaMap_eq_of_domain
    (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
      ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
    (hx : jetKernelFiniteHistoryDomain C g D H j S hd htrim x) :
    jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread x =
      jetFlowLocalEncode (jetFlowBetaFromWithSampling (jetKernelCanonicalIntegration g) D
        (jetFlowHistoryAdd H j x.2) x.1.val j) := by
  let Q := jetKernelTreeFlowNormParameters C D j
  let a : Fin (j + 1) := ⟨j, by omega⟩
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega) x
  let l := jetFlowLocalEncode (H.localCoefficients j) + (x.2 a).1
  have hmodel := jetKernelFiniteHistoryMap_kernel_of_domain C g D H j S hd htrim x hx
  have hl : jetFlowLocalDecode l = (jetFlowHistoryAdd H j x.2).localCoefficients j := by
    simp only [jetFlowHistoryAdd, dite_eq_left (show j < j + 1 by omega)]
    rfl
  have hz : (jetFlowHistoryAdd H j x.2).normalization j = H.normalization j + (x.2 a).2 := by
    simp only [jetFlowHistoryAdd, dite_eq_left (show j < j + 1 by omega)]
    rfl
  have hVe : (jetKernelFlowInputChart p Q (I, l)).val =
      (JetKernel.localize p (infraredScale D j)
        ((jetFlowHistoryAdd H j x.2).localCoefficients j)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val j) := by
    rw [jetKernelFlowInputChart_kernel, hl, show I.val = _ from hmodel j (by omega)]
    apply JetKernel.ext_value
    funext n b y
    exact add_comm _ _
  have hvsmall : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1 := (hx a).1.le
  have he := (S j le_rfl).jointBetaReadoutMap_eq Q C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le
    (by intro K hK; exact hread K hK) (jetKernelFlowInputChart p Q (I, l))
    (H.normalization j + (x.2 a).2) hvsmall
  change jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread x = _ at he
  change _ = jetFlowLocalEncode
    (((((jetKernelCanonicalIntegration (fun _ => g j)).integration 0
      (jetKernelFlowInputChart p Q (I, l)).val).normalize (H.normalization j + (x.2 a).2)).add
        (((jetKernelFlowInputChart p Q (I, l)).val.normalize (H.normalization j + (x.2 a).2)).smul (-1))).localReadout
          (infraredScale D j / 2)) at he
  rw [hVe, jetKernelCanonicalIntegration_at_zero, ← hz, ← infraredScale_succ] at he
  exact he

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryDomain_eventually`

```lean
theorem jetKernelFiniteHistoryDomain_eventually
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 ∀ᶠ x in 𝓝 (I₀, 0), jetKernelFiniteHistoryDomain C g D H j S hd htrim x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_kernel_of_domain`

```lean
theorem jetKernelFiniteHistoryMap_kernel_of_domain
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
 (hx: jetKernelFiniteHistoryDomain C g D H j S hd htrim x):
 ∀ h (hh: h ≤ j + 1),
 (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val =
 jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val h
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryBetaMap_eq_of_domain`

```lean
theorem jetKernelFiniteHistoryBetaMap_eq_of_domain
 (hread: ∀ K: JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
 ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude: ℝ) ≤
 ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
 (hx: jetKernelFiniteHistoryDomain C g D H j S hd htrim x):
 jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread x =
 jetFlowLocalEncode (jetFlowBetaFromWithSampling (jetKernelCanonicalIntegration g) D
 (jetFlowHistoryAdd H j x.2) x.1.val j)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
