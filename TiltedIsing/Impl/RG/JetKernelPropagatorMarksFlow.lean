-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksGram
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell
import Mathlib.Tactic

/-!
# The input at a marked propagator scale is unchanged

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. Perturbing the
covariance at scale k leaves all previous integrations, and hence V_k,
unchanged. These are identities of full signed kernels before norms.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- A single integration uses only the covariance at its own scale. -/
theorem jetKernelTree_integration_eq_of_shell_eq
    {p : Fin 2 → ℝ × ℝ} (g g' : ℕ → JetKernelOneStepPairingData p)
    (h : ℕ) (heq : g' h = g h) (V : JetKernel p) :
    (jetKernelCanonicalIntegration g').integration h V =
      (jetKernelCanonicalIntegration g).integration h V := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, heq]

/-- Prefix causality for the actual recursion, independent of a realization. -/
theorem jetKernelTree_irrelevantFlow_eq_of_integration_prefix
    {p : Fin 2 → ℝ × ℝ} (G G' : JetKernelIntegration p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (h : ℕ) (heq : ∀ i < h, ∀ V, G'.integration i V = G.integration i V) :
    G'.irrelevantFlow D H V₀ h = G.irrelevantFlow D H V₀ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [G'.irrelevantFlow_succ, G.irrelevantFlow_succ]
    unfold JetKernelIntegration.flowOutput JetKernelIntegration.flowInput
    rw [ih (fun i hi => heq i (by omega)), heq h (by omega)]

/-- Covariances on scales below h determine I_h completely, including
the initial trimming and every normalization ratio. -/
theorem jetKernelTree_irrelevantFlow_eq_of_shell_prefix
    {p : Fin 2 → ℝ × ℝ} (g g' : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (h : ℕ) (heq : ∀ i < h, g' i = g i) :
    (jetKernelCanonicalIntegration g').irrelevantFlow D H V₀ h =
      (jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h := by
  apply jetKernelTree_irrelevantFlow_eq_of_integration_prefix
  intro i hi V
  exact jetKernelTree_integration_eq_of_shell_eq g g' i (heq i hi) V

/-- The actual input to a perturbed shell is independent of its complex
parameter. Thus the factor N_k(V_k) in the Cauchy estimate is the original
input norm, rather than a perturbed input requiring another estimate. -/
theorem jetPropagatorMark_flowInput_eq
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (δg : JetKernelOneStepPairingData p) (θ : ℂ) (k : ℕ)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) :
    (jetKernelCanonicalIntegration (Function.update g k ((g k).perturb δg θ))).flowInput
      D H V₀ k = (jetKernelCanonicalIntegration g).flowInput D H V₀ k := by
  unfold JetKernelIntegration.flowInput
  rw [jetKernelTree_irrelevantFlow_eq_of_shell_prefix g
    (Function.update g k ((g k).perturb δg θ)) D H V₀ k
      (fun i hi => Function.update_of_ne (by omega : i ≠ k) _ _)]

end TiltedIsing.Impl.RG

/-!
## Statements

### `jetKernelTree_integration_eq_of_shell_eq`

```lean
theorem jetKernelTree_integration_eq_of_shell_eq
 {p: Fin 2 → ℝ × ℝ} (g g' : ℕ → JetKernelOneStepPairingData p)
 (h: ℕ) (heq: g' h = g h) (V: JetKernel p):
 (jetKernelCanonicalIntegration g').integration h V =
 (jetKernelCanonicalIntegration g).integration h V
```

Quantifiers: the displayed binders, in order.
Hypotheses: the displayed primitive data, prefix equalities or the exact interface.
Conclusion: the proposition following the final binder colon.

This is an internal helper; no source-node completion is asserted.

### `jetKernelTree_irrelevantFlow_eq_of_integration_prefix`

```lean
theorem jetKernelTree_irrelevantFlow_eq_of_integration_prefix
 {p: Fin 2 → ℝ × ℝ} (G G' : JetKernelIntegration p)
 (D: InfraredShellData) (H: JetKernelPrescribedHistory) (V₀ : JetKernel p)
 (h: ℕ) (heq: ∀ i < h, ∀ V, G'.integration i V = G.integration i V):
 G'.irrelevantFlow D H V₀ h = G.irrelevantFlow D H V₀ h
```

Quantifiers: the displayed binders, in order.
Hypotheses: the displayed primitive data, prefix equalities or the exact interface.
Conclusion: the proposition following the final binder colon.

This is an internal helper; no source-node completion is asserted.

### `jetKernelTree_irrelevantFlow_eq_of_shell_prefix`

```lean
theorem jetKernelTree_irrelevantFlow_eq_of_shell_prefix
 {p: Fin 2 → ℝ × ℝ} (g g' : ℕ → JetKernelOneStepPairingData p)
 (D: InfraredShellData) (H: JetKernelPrescribedHistory) (V₀ : JetKernel p)
 (h: ℕ) (heq: ∀ i < h, g' i = g i):
 (jetKernelCanonicalIntegration g').irrelevantFlow D H V₀ h =
 (jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h
```

Quantifiers: the displayed binders, in order.
Hypotheses: the displayed primitive data, prefix equalities or the exact interface.
Conclusion: the proposition following the final binder colon.

This is an internal helper; no source-node completion is asserted.

### `jetPropagatorMark_flowInput_eq`

```lean
theorem jetPropagatorMark_flowInput_eq
 {p: Fin 2 → ℝ × ℝ} (g: ℕ → JetKernelOneStepPairingData p)
 (δg: JetKernelOneStepPairingData p) (θ : ℂ) (k: ℕ)
 (D: InfraredShellData) (H: JetKernelPrescribedHistory) (V₀ : JetKernel p):
 (jetKernelCanonicalIntegration (Function.update g k ((g k).perturb δg θ))).flowInput
 D H V₀ k = (jetKernelCanonicalIntegration g).flowInput D H V₀ k
```

Quantifiers: the displayed binders, in order.
Hypotheses: the displayed primitive data, prefix equalities or the exact interface.
Conclusion: the proposition following the final binder colon.

This is an internal helper; no source-node completion is asserted.

-/
