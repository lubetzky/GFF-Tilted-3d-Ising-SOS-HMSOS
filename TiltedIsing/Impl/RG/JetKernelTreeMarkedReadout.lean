-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeMarkedBranching
public import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-!
# The positive marked root mass read by beta

`flowBeta` subtracts the normalized carry before taking the readout.
Accordingly the root index here consists of contracted one-child and
branching vertices. Its distinguished child is a marked subtree or the local insertion
at the root scale; all other children use the unmarked positive input family.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The marked child can be in a self-contraction or in any branching slot. -/
abbrev JetKernelTreeMarkedRootIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I J : Type) :=
  (G.selfDatum h × J) ⊕ JetKernelTreeMarkedBranchingIndex G h I J

/-- Signed untrimmed root terms; every descendant is supplied by K. -/
@[expose] noncomputable def jetKernelTreeMarkedRootTerm {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) {I J : Type} (K : I → JetKernel p) (M : J → JetKernel p) (ζ : ℂ) :
    JetKernelTreeMarkedRootIndex G h I J → JetKernel p :=
  Sum.elim (fun ai => (G.self h ai.1 (M ai.2)).normalize ζ)
    (jetKernelTreeMarkedBranchingTerm G h K M ζ)

/-- The full positive contracted-root mass has the beta-kernel majorant,
with the complete INPUT mass x. This estimates individual root terms
before summing, and includes local endpoints linearly in x. -/
theorem jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I J : Type} (K : I → JetKernel p) (M : J → JetKernel p)
    (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m) (hCs : 0 ≤ Cs)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hM : (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeMarkedRootTerm G h K M ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 4 * (c₁ / cΓ) * x) * m) := by
  have hs := (jetKernelTree_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
    hA hζ hreserve M).trans (mul_le_mul_right hM _)
  have hb := jetKernelTreeMarkedBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve K M x m hx hm hK hM hlam hsmall
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have hs' : (∑' ai : G.selfDatum h × J,
      ((G.self h ai.1 (M ai.2)).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal m := by
    rw [ENNReal.tsum_prod']
    exact hs
  apply (add_le_add hs' hb).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Cs * (Real.sqrt cΓ / ρ) ^ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

/-- Sum of absolute individual beta readouts. The universal readout
constant precedes the integration, scale, child family and its type.
This does not replace a sum of norms by the norm of a signed sum. -/
theorem jetKernelTreeMarkedRootTerm_sum_readout_le (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (p : Fin 2 → ℝ × ℝ) (G : JetKernelIntegration p)
      (h : ℕ) (ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ),
      G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ →
      ‖ζ - 1‖ ≤ ε →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ∀ (I J : Type) (K : I → JetKernel p) (M : J → JetKernel p) (x m : ℝ),
      1 ≤ ρ → 0 < s → 0 ≤ x → 0 ≤ m → 0 ≤ Cs →
      (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x →
      (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m →
      0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      (∑' t, ENNReal.ofReal
        (((jetKernelTreeMarkedRootTerm G h K M ζ t).localReadout (s / 2)).magnitude : ℝ)) ≤
      ENNReal.ofReal (CL * ρ⁻¹ ^ 2 *
        ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 4 * (c₁ / cΓ) * x) * m)) := by
  obtain ⟨CL, hCL, hread⟩ := jetLocalReadout_pretrim_bound κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro p G h ρ s c₁ cΓ Cs ε ζ hA hζ hreserve I J K M x m hρ hs hx hm hCs hK hM hlam hsmall
  calc
    _ ≤ ∑' t, ENNReal.ofReal (CL * ρ⁻¹ ^ 2) *
        (jetKernelTreeMarkedRootTerm G h K M ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_le_tsum (fun t => hread p _ ρ s hρ hs)
    _ = ENNReal.ofReal (CL * ρ⁻¹ ^ 2) * ∑' t,
        (jetKernelTreeMarkedRootTerm G h K M ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (CL * ρ⁻¹ ^ 2) * ENNReal.ofReal
        ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 4 * (c₁ / cΓ) * x) * m) :=
      mul_le_mul_right (jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le
        G h κ ρ s c₁ cΓ Cs ε ζ hA hζ hreserve K M x m hx hm hCs hK hM hlam hsmall) _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le`

```lean
theorem jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (h: ℕ)
 (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
 (hA: G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
 (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 {I J: Type} (K: I → JetKernel p) (M: J → JetKernel p)
 (x m: ℝ) (hx: 0 ≤ x) (hm: 0 ≤ m) (hCs: 0 ≤ Cs)
 (hK: (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
 (hM: (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m)
 (hlam: 0 ≤ c₁ / cΓ) (hsmall: (c₁ / cΓ) * x ≤ 1):
 (∑' t, (jetKernelTreeMarkedRootTerm G h K M ζ t).pretrimNorm κ ρ s) ≤
 ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 4 * (c₁ / cΓ) * x) * m)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeMarkedRootTerm_sum_readout_le`

```lean
theorem jetKernelTreeMarkedRootTerm_sum_readout_le (κ : ℝ) (hκ : 0 < κ):
 ∃ CL: ℝ, 0 < CL ∧ ∀ (p: Fin 2 → ℝ × ℝ) (G: JetKernelIntegration p)
 (h: ℕ) (ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ),
 G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ →
 ‖ζ - 1‖ ≤ ε →
 (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
 ∀ (I J: Type) (K: I → JetKernel p) (M: J → JetKernel p) (x m: ℝ),
 1 ≤ ρ → 0 < s → 0 ≤ x → 0 ≤ m → 0 ≤ Cs →
 (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x →
 (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m →
 0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
 (∑' t, ENNReal.ofReal
 (((jetKernelTreeMarkedRootTerm G h K M ζ t).localReadout (s / 2)).magnitude: ℝ)) ≤
 ENNReal.ofReal (CL * ρ⁻¹ ^ 2 *
 ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 4 * (c₁ / cΓ) * x) * m))
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
