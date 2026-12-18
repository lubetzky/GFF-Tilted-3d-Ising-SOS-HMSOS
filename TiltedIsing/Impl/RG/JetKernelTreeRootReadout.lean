-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
public import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-!
# The positive root mass read by beta

`flowBeta` subtracts the normalized carry before taking the readout.
Accordingly the root index here consists of contracted one-child and
branching vertices. Its children are untrimmed input leaves or trimmed
subtrees; the root itself is untrimmed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Exactly the root roles left after the carry subtraction in beta. -/
abbrev JetKernelTreeContractedRootIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I : Type*) :=
  (G.selfDatum h × I) ⊕ JetKernelTreeBranchingIndex G h I

/-- Signed untrimmed root terms; every descendant is supplied by K. -/
@[expose] noncomputable def jetKernelTreeContractedRootTerm {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) {I : Type*} (K : I → JetKernel p) (ζ : ℂ) :
    JetKernelTreeContractedRootIndex G h I → JetKernel p :=
  Sum.elim (fun ai => (G.self h ai.1 (K ai.2)).normalize ζ)
    (jetKernelTreeBranchingTerm G h K ζ)

/-- The full positive contracted-root mass has the beta-kernel majorant,
with the complete INPUT mass x. This estimates individual root terms
before summing, and includes local endpoints linearly in x. -/
theorem jetKernelTreeContractedRootTerm_sum_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hCs : 0 ≤ Cs)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeContractedRootTerm G h K ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x) := by
  have hs := (jetKernelTree_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
    hA hζ hreserve K).trans (mul_le_mul_right hK _)
  have hb := jetKernelTreeBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve K x hx hK hlam hsmall
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have hs' : (∑' ai : G.selfDatum h × I,
      ((G.self h ai.1 (K ai.2)).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal x := by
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
theorem jetKernelTreeContractedRootTerm_sum_readout_le (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (p : Fin 2 → ℝ × ℝ) (G : JetKernelIntegration p)
      (h : ℕ) (ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ),
      G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ →
      ‖ζ - 1‖ ≤ ε →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ∀ (I : Type*) (K : I → JetKernel p) (x : ℝ),
      1 ≤ ρ → 0 < s → 0 ≤ x → 0 ≤ Cs →
      (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x →
      0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      (∑' t, ENNReal.ofReal
        (((jetKernelTreeContractedRootTerm G h K ζ t).localReadout (s / 2)).magnitude : ℝ)) ≤
      ENNReal.ofReal (CL * ρ⁻¹ ^ 2 *
        ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x)) := by
  obtain ⟨CL, hCL, hread⟩ := jetLocalReadout_pretrim_bound κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro p G h ρ s c₁ cΓ Cs ε ζ hA hζ hreserve I K x hρ hs hx hCs hK hlam hsmall
  calc
    _ ≤ ∑' t, ENNReal.ofReal (CL * ρ⁻¹ ^ 2) *
        (jetKernelTreeContractedRootTerm G h K ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_le_tsum (fun t => hread p _ ρ s hρ hs)
    _ = ENNReal.ofReal (CL * ρ⁻¹ ^ 2) * ∑' t,
        (jetKernelTreeContractedRootTerm G h K ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (CL * ρ⁻¹ ^ 2) * ENNReal.ofReal
        ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x) :=
      mul_le_mul_right (jetKernelTreeContractedRootTerm_sum_pretrimNorm_le
        G h κ ρ s c₁ cΓ Cs ε ζ hA hζ hreserve K x hx hCs hK hlam hsmall) _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeContractedRootTerm_sum_pretrimNorm_le`

```lean
theorem jetKernelTreeContractedRootTerm_sum_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hCs : 0 ≤ Cs)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeContractedRootTerm G h K ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContractedRootTerm_sum_readout_le`

```lean
theorem jetKernelTreeContractedRootTerm_sum_readout_le (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (p : Fin 2 → ℝ × ℝ) (G : JetKernelIntegration p)
      (h : ℕ) (ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ),
      G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ →
      ‖ζ - 1‖ ≤ ε →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ∀ (I : Type*) (K : I → JetKernel p) (x : ℝ),
      1 ≤ ρ → 0 < s → 0 ≤ x → 0 ≤ Cs →
      (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x →
      0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      (∑' t, ENNReal.ofReal
        (((jetKernelTreeContractedRootTerm G h K ζ t).localReadout (s / 2)).magnitude : ℝ)) ≤
      ENNReal.ofReal (CL * ρ⁻¹ ^ 2 *
        ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
