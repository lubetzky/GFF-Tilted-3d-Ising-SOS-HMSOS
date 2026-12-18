-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeMarkedStep
public import TiltedIsing.Impl.RG.JetKernelTreePreabsorption
import Mathlib.Tactic

/-!
# A distinguished endpoint propagated through the reduced family

The marked branch is expanded at every subsequent scale. Its siblings
are arbitrary members of the unmarked positive input family, including
local endpoints. The positive input mass is used throughout.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Marked paths starting from an arbitrary absolute scale. The initial
marked family may be an initial endpoint or a local insertion already
contracted at its own scale. -/
@[expose] def JetKernelTreeMarkedIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (I : ℕ → Type) (J₀ : Type) (k : ℕ) : ℕ → Type
  | 0 => J₀
  | n + 1 => JetKernelTreeMarkedStepIndex G (n + k) (I (n + k))
      (JetKernelTreeMarkedIndex G I J₀ k n)

/-- Actual signed marked kernels, with no scalar weights substituted
for their contractions. K is the entire unmarked sibling family. -/
@[expose] noncomputable def jetKernelTreeMarkedFamily
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I : ℕ → Type}
    (K : (h : ℕ) → I h → JetKernel p) {J₀ : Type} (M₀ : J₀ → JetKernel p) (k : ℕ) :
    (n : ℕ) → JetKernelTreeMarkedIndex G I J₀ k n → JetKernel p
  | 0 => M₀
  | n + 1 => jetKernelTreeMarkedStepTerm G D (n + k) (K (n + k))
      (jetKernelTreeMarkedFamily G D H K M₀ k n) (H.normalization (n + k))

/-- Every propagated marked term is irrelevant, before summation. -/
theorem jetKernelTreeMarkedFamily_isIrrelevant
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I : ℕ → Type}
    (K : (h : ℕ) → I h → JetKernel p) {J₀ : Type} (M₀ : J₀ → JetKernel p) (k : ℕ)
    (hM₀ : ∀ t, (M₀ t).IsIrrelevant) :
    ∀ n t, (jetKernelTreeMarkedFamily G D H K M₀ k n t).IsIrrelevant := by
  intro n
  induction n with
  | zero => exact hM₀
  | succ n ih =>
    rintro (t | (t | t))
    · exact (ih t).normalize _
    · exact ((G.self (n + k) t.1
        (jetKernelTreeMarkedFamily G D H K M₀ k n t.2)).normalize
          (H.normalization (n + k))).trim_isIrrelevant D (n + k + 1)
    · exact (jetKernelTreeMarkedBranchingTerm G (n + k) (K (n + k))
        (jetKernelTreeMarkedFamily G D H K M₀ k n) (H.normalization (n + k)) t).trim_isIrrelevant D (n + k + 1)

/-- Positive short memory for the literal marked family. The scalar
step reserve is to be instantiated with the pre-absorption tangent
reserve; it is not a claim about the norm of the signed flow. -/
theorem jetKernelTreeMarkedFamily_sum_normAt_le_subsolution
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I : ℕ → Type}
    (K : (h : ℕ) → I h → JetKernel p) {J₀ : Type} (M₀ : J₀ → JetKernel p)
    (k N : ℕ) (κ ρ c₁ cΓ Cs ε cR : ℝ) (x u : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hεsmall : ε ≤ 1 / 96)
    (hcR : 0 ≤ cR) (hCs : 0 ≤ Cs) (hu : ∀ n, 0 ≤ u n)
    (hM₀ : ∀ t, (M₀ t).IsIrrelevant)
    (hinit : (∑' t, (M₀ t).normAt κ ρ (infraredScale D k)) ≤ ENNReal.ofReal (u 0))
    (hx : ∀ n < N, 0 ≤ x (n + k))
    (hK : ∀ n < N, (∑' i, (K (n + k) i).normAt κ ρ (infraredScale D (n + k))) ≤
      ENNReal.ofReal (x (n + k)))
    (hA : ∀ n < N, G.OneStepEstimate (n + k) κ ρ (infraredScale D (n + k))
      c₁ cΓ Cs ε (H.normalization (n + k)))
    (hζ : ∀ n < N, ‖H.normalization (n + k) - 1‖ ≤ ε)
    (hreserve : ∀ n < N, (2 * ‖H.normalization (n + k)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ n < N, ∀ L : JetKernel p,
      (L.trim D (n + k + 1)).normAt κ ρ (infraredScale D (n + k) / 2) ≤
        ENNReal.ofReal cR * L.pretrimNorm κ ρ (infraredScale D (n + k)))
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : ∀ n < N, (c₁ / cΓ) * x (n + k) ≤ 1)
    (hstep : ∀ n < N, (jetFlowCarryDecay + 4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2 +
      4 * cR * (c₁ / cΓ) * x (n + k)) * u n ≤ u (n + 1)) :
    ∀ n ≤ N,
      (∑' t, (jetKernelTreeMarkedFamily G D H K M₀ k n t).normAt κ ρ
        (infraredScale D (n + k))) ≤ ENNReal.ofReal (u n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [Nat.add_zero, Nat.zero_add, jetKernelTreeMarkedFamily, JetKernelTreeMarkedIndex] using hinit
  | succ n ih =>
    intro hn
    have hn' : n < N := by omega
    have hb := jetKernelTreeMarkedStepTerm_sum_normAt_le G D (n + k)
      κ ρ (infraredScale D (n + k)) c₁ cΓ Cs ε cR (x (n + k)) (u n)
      (H.normalization (n + k)) hκ hρ
      (div_pos D.dStar.property (by positivity)) hεsmall hcR hCs
      (hA n hn') (hζ n hn') (hreserve n hn') (htrim n hn')
      (K (n + k)) (jetKernelTreeMarkedFamily G D H K M₀ k n)
      (jetKernelTreeMarkedFamily_isIrrelevant G D H K M₀ k hM₀ n)
      (hx n hn') (hu n) (hK n hn') (ih (by omega))
    have hb' := hb
    rw [show (n + 1) + k = n + k + 1 by omega, infraredScale_succ]
    change (∑' t, (jetKernelTreeMarkedStepTerm G D (n + k) (K (n + k))
      (jetKernelTreeMarkedFamily G D H K M₀ k n) (H.normalization (n + k)) t).normAt
        κ ρ (infraredScale D (n + k) / 2)) ≤ _
    apply (hb' hlam (hsmall n hn')).trans
    apply ENNReal.ofReal_le_ofReal
    exact hstep n hn'

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeMarkedFamily_isIrrelevant`

```lean
theorem jetKernelTreeMarkedFamily_isIrrelevant
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) {I: ℕ → Type}
 (K: (h: ℕ) → I h → JetKernel p) {J₀ : Type} (M₀ : J₀ → JetKernel p) (k: ℕ)
 (hM₀ : ∀ t, (M₀ t).IsIrrelevant):
 ∀ n t, (jetKernelTreeMarkedFamily G D H K M₀ k n t).IsIrrelevant
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeMarkedFamily_sum_normAt_le_subsolution`

```lean
theorem jetKernelTreeMarkedFamily_sum_normAt_le_subsolution
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) {I: ℕ → Type}
 (K: (h: ℕ) → I h → JetKernel p) {J₀ : Type} (M₀ : J₀ → JetKernel p)
 (k N: ℕ) (κ ρ c₁ cΓ Cs ε cR: ℝ) (x u: ℕ → ℝ)
 (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hεsmall: ε ≤ 1 / 96)
 (hcR: 0 ≤ cR) (hCs: 0 ≤ Cs) (hu: ∀ n, 0 ≤ u n)
 (hM₀ : ∀ t, (M₀ t).IsIrrelevant)
 (hinit: (∑' t, (M₀ t).normAt κ ρ (infraredScale D k)) ≤ ENNReal.ofReal (u 0))
 (hx: ∀ n < N, 0 ≤ x (n + k))
 (hK: ∀ n < N, (∑' i, (K (n + k) i).normAt κ ρ (infraredScale D (n + k))) ≤
 ENNReal.ofReal (x (n + k)))
 (hA: ∀ n < N, G.OneStepEstimate (n + k) κ ρ (infraredScale D (n + k))
 c₁ cΓ Cs ε (H.normalization (n + k)))
 (hζ : ∀ n < N, ‖H.normalization (n + k) - 1‖ ≤ ε)
 (hreserve: ∀ n < N, (2 * ‖H.normalization (n + k)‖) ^ (-(1 / 2 : ℝ)) +
 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (htrim: ∀ n < N, ∀ L: JetKernel p,
 (L.trim D (n + k + 1)).normAt κ ρ (infraredScale D (n + k) / 2) ≤
 ENNReal.ofReal cR * L.pretrimNorm κ ρ (infraredScale D (n + k)))
 (hlam: 0 ≤ c₁ / cΓ) (hsmall: ∀ n < N, (c₁ / cΓ) * x (n + k) ≤ 1)
 (hstep: ∀ n < N, (jetFlowCarryDecay + 4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2 +
 4 * cR * (c₁ / cΓ) * x (n + k)) * u n ≤ u (n + 1)):
 ∀ n ≤ N,
 (∑' t, (jetKernelTreeMarkedFamily G D H K M₀ k n t).normAt κ ρ
 (infraredScale D (n + k))) ≤ ENNReal.ofReal (u n)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
