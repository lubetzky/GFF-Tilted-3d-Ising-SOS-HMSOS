-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFlow
public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import Mathlib.Tactic

/-!
# Exact suffix identification for a marked shell

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. All scales below
are absolute scales. Restarting at k does not resample or trim the
initial value again, and retains the original shell data and history.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The actual recursion restarted at an arbitrary absolute scale. -/
@[expose] noncomputable def jetFlowSuffix
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) : ℕ → JetKernel p
  | 0 => I
  | n + 1 => ((G.integration (k + n)
      ((JetKernel.localize p (infraredScale D (k + n))
        (H.localCoefficients (k + n))).add (jetFlowSuffix G D H k I n))).normalize
          (H.normalization (k + n))).trim D (k + n + 1)

/-- The beta readout on that suffix, with the propagated input removed. -/
@[expose] noncomputable def jetFlowBetaSuffix
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) (n : ℕ) :
    JetLocalCoefficients :=
  let V := (JetKernel.localize p (infraredScale D (k + n))
    (H.localCoefficients (k + n))).add (jetFlowSuffix G D H k I n)
  (((G.integration (k + n) V).normalize (H.normalization (k + n))).add
    ((V.normalize (H.normalization (k + n))).smul (-1))).localReadout
      (infraredScale D (k + n + 1))

/-- Restarting is an exact signed identity, with no convergence assumption. -/
theorem jetFlowSuffix_eq_flowFrom
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (k n : ℕ) :
    jetFlowSuffix G D H k (jetFlowFrom G D H I k) n =
      jetFlowFrom G D H I (k + n) := by
  induction n with
  | zero => simp only [jetFlowSuffix, Nat.add_zero]
  | succ n ih =>
      simp only [jetFlowSuffix, ih, Nat.add_succ, jetFlowFrom]
      rfl

/-- Restart the physical flow at its actual irrelevant value. -/
theorem jetFlowSuffix_eq_irrelevantFlow
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (k n : ℕ) :
    jetFlowSuffix G D H k (G.irrelevantFlow D H V₀ k) n =
      G.irrelevantFlow D H V₀ (k + n) := by
  simpa only [jetFlowFrom_eq_irrelevantFlow] using
    jetFlowSuffix_eq_flowFrom G D H (V₀.trim D 0) k n

/-- Equality of future integration maps suffices for equality of suffixes. -/
theorem jetFlowSuffix_eq_of_integration_suffix
    {p : Fin 2 → ℝ × ℝ} (G G' : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (k n : ℕ)
    (heq : ∀ i, k ≤ i → ∀ V, G'.integration i V = G.integration i V) :
    jetFlowSuffix G' D H k I n = jetFlowSuffix G D H k I n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [jetFlowSuffix, ih, heq (k + n) (by omega)]

/-- The suffix beta is exactly the original beta at the absolute scale. -/
theorem jetFlowBetaSuffix_eq_flowBeta
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (k n : ℕ) :
    jetFlowBetaSuffix G D H k (G.irrelevantFlow D H V₀ k) n =
      G.flowBeta D H V₀ (k + n) := by
  unfold jetFlowBetaSuffix JetKernelIntegration.flowBeta
    JetKernelIntegration.flowOutput JetKernelIntegration.flowInput
  rw [jetFlowSuffix_eq_irrelevantFlow]

/-- A perturbation at shell k is entirely an initial insertion for the
unperturbed suffix starting at k+1. This identifies the full signed kernel. -/
theorem jetPropagatorMark_irrelevantFlow_suffix
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (δg : JetKernelOneStepPairingData p) (θ : ℂ) (k n : ℕ)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) :
    let G := jetKernelCanonicalIntegration g
    let Gθ := jetKernelCanonicalIntegration (Function.update g k ((g k).perturb δg θ))
    Gθ.irrelevantFlow D H V₀ (k + 1 + n) =
      jetFlowSuffix G D H (k + 1) (Gθ.irrelevantFlow D H V₀ (k + 1)) n := by
  dsimp only
  rw [← jetFlowSuffix_eq_irrelevantFlow]
  apply jetFlowSuffix_eq_of_integration_suffix
  intro i hi V
  apply jetKernelTree_integration_eq_of_shell_eq
  exact Function.update_of_ne (by omega : i ≠ k) _ _

/-- The same identification for the actual beta readout, beyond the
marked shell. The immediate beta at k is handled by its one-step bound. -/
theorem jetPropagatorMark_flowBeta_suffix
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (δg : JetKernelOneStepPairingData p) (θ : ℂ) (k n : ℕ)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) :
    let G := jetKernelCanonicalIntegration g
    let Gθ := jetKernelCanonicalIntegration (Function.update g k ((g k).perturb δg θ))
    Gθ.flowBeta D H V₀ (k + 1 + n) =
      jetFlowBetaSuffix G D H (k + 1) (Gθ.irrelevantFlow D H V₀ (k + 1)) n := by
  dsimp only
  unfold JetKernelIntegration.flowBeta JetKernelIntegration.flowOutput
    JetKernelIntegration.flowInput jetFlowBetaSuffix
  rw [jetPropagatorMark_irrelevantFlow_suffix]
  rw [jetKernelTree_integration_eq_of_shell_eq g
    (Function.update g k ((g k).perturb δg θ)) (k + 1 + n)
    (Function.update_of_ne (by omega : k + 1 + n ≠ k) _ _)]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are assembly helpers or diagnostics, not source-node declarations.

### `jetFlowSuffix_eq_flowFrom`

```lean
theorem jetFlowSuffix_eq_flowFrom
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (I: JetKernel p) (k n: ℕ):
 jetFlowSuffix G D H k (jetFlowFrom G D H I k) n =
 jetFlowFrom G D H I (k + n)
```

Parameters: G, D, H are unchanged integration, shell and history data; I is any independent initial value; k and n are arbitrary natural scales.

Conclusion: restarting at the actual k-th value gives the original value at k+n.

### `jetFlowSuffix_eq_irrelevantFlow`

```lean
theorem jetFlowSuffix_eq_irrelevantFlow
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (V₀ : JetKernel p) (k n: ℕ):
 jetFlowSuffix G D H k (G.irrelevantFlow D H V₀ k) n =
 G.irrelevantFlow D H V₀ (k + n)
```

Parameters: G, D, H, physical V₀ and arbitrary k,n.

Conclusion: the suffix starting at the actual irrelevant value equals the physical irrelevant flow at k+n, including the original initial trimming.

### `jetFlowSuffix_eq_of_integration_suffix`

```lean
theorem jetFlowSuffix_eq_of_integration_suffix
 {p: Fin 2 → ℝ × ℝ} (G G' : JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (I: JetKernel p) (k n: ℕ)
 (heq: ∀ i, k ≤ i → ∀ V, G'.integration i V = G.integration i V):
 jetFlowSuffix G' D H k I n = jetFlowSuffix G D H k I n
```

Parameters: G,G′, D,H, a shared starting kernel I, and scales k,n.

Hypothesis: heq identifies every integration map at every absolute scale i≥k, for every input V.

Conclusion: the two suffix kernels are equal.

### `jetFlowBetaSuffix_eq_flowBeta`

```lean
theorem jetFlowBetaSuffix_eq_flowBeta
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (V₀ : JetKernel p) (k n: ℕ):
 jetFlowBetaSuffix G D H k (G.irrelevantFlow D H V₀ k) n =
 G.flowBeta D H V₀ (k + n)
```

Parameters: G,D,H,V₀,k,n.

Conclusion: the suffix beta readout equals the actual beta at absolute scale k+n.

### `jetPropagatorMark_irrelevantFlow_suffix`

```lean
theorem jetPropagatorMark_irrelevantFlow_suffix
 {p: Fin 2 → ℝ × ℝ} (g: ℕ → JetKernelOneStepPairingData p)
 (δg: JetKernelOneStepPairingData p) (θ : ℂ) (k n: ℕ)
 (D: InfraredShellData) (H: JetKernelPrescribedHistory) (V₀ : JetKernel p):
 let G := jetKernelCanonicalIntegration g
 let Gθ := jetKernelCanonicalIntegration (Function.update g k ((g k).perturb δg θ))
 Gθ.irrelevantFlow D H V₀ (k + 1 + n) =
 jetFlowSuffix G D H (k + 1) (Gθ.irrelevantFlow D H V₀ (k + 1)) n
```

Parameters: g is the shell family, δg the marked shell direction, θ its complex parameter, k the marked absolute scale, n the remaining suffix length, and D,H,V₀ the original data.

Conclusion: the perturbed physical flow beyond k is the unperturbed suffix starting at the perturbed value at k+1.

### `jetPropagatorMark_flowBeta_suffix`

```lean
theorem jetPropagatorMark_flowBeta_suffix
 {p: Fin 2 → ℝ × ℝ} (g: ℕ → JetKernelOneStepPairingData p)
 (δg: JetKernelOneStepPairingData p) (θ : ℂ) (k n: ℕ)
 (D: InfraredShellData) (H: JetKernelPrescribedHistory) (V₀ : JetKernel p):
 let G := jetKernelCanonicalIntegration g
 let Gθ := jetKernelCanonicalIntegration (Function.update g k ((g k).perturb δg θ))
 Gθ.flowBeta D H V₀ (k + 1 + n) =
 jetFlowBetaSuffix G D H (k + 1) (Gθ.irrelevantFlow D H V₀ (k + 1)) n
```

Parameters: g, δg, θ, k,n,D,H,V₀ as in the kernel suffix identity.

Conclusion: the actual perturbed beta at k+1+n equals the unperturbed suffix beta with the perturbed initial insertion.
-/
