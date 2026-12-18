-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeRootReadout
public import TiltedIsing.Impl.RG.JetKernelTreeRootSeriesIdentities
public import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import Mathlib.Tactic

/-!
# Signed contracted-root identification

The root is left untrimmed and the carry cancels as a signed kernel
identity. The positive datum sum supplies every regrouping hypothesis.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Positive root mass supplies joint coefficient convergence before
any root-index rearrangement. -/
theorem jetKernelTreeContractedRoot_coefficient_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hCs : 0 ≤ Cs)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    ∀ n a z, Summable (fun t => (jetKernelTreeContractedRootTerm G h K ζ t).value n a z) := by
  have hm := jetKernelTreeContractedRootTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve K x hx hCs hK hlam hsmall
  have hf := jetKernelTree_sum_normAt_half_lt_top_of_pretrim
    (jetKernelTreeContractedRootTerm G h K ζ) κ ρ s hκ hs.le
    (hm.trans_lt ENNReal.ofReal_lt_top)
  exact jetKernelTree_coefficient_summable_all _ κ ρ (s / 2) hρ (by positivity) hf

/-- The root value splits before any infinite series is rearranged. -/
theorem jetKernelTreeContractedRoot_value
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (t : JetKernelTreeContractedRootIndex G h I) :
    (jetKernelTreeContractedRootTerm G h K ζ t).value n a z =
      Sum.elim (fun zi : G.selfDatum h × I =>
        ((G.self h zi.1 (K zi.2)).normalize ζ).value n a z)
        (fun t => (jetKernelTreeBranchingTerm G h K ζ t).value n a z) t := by
  cases t <;> rfl

/-- The signed root split follows from joint convergence. -/
theorem jetKernelTreeContractedRoot_tsum_split
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hc : ∀ n a z, Summable (fun t =>
      (jetKernelTreeContractedRootTerm G h K ζ t).value n a z)) :
    JetKernel.tsum (jetKernelTreeContractedRootTerm G h K ζ) =
      (JetKernel.tsum (fun zi : G.selfDatum h × I =>
        (G.self h zi.1 (K zi.2)).normalize ζ)).add
      (JetKernel.tsum (jetKernelTreeBranchingTerm G h K ζ)) := by
  apply JetKernel.ext_value
  funext n a z
  have hc' := hc n a z
  simp_rw [jetKernelTreeContractedRoot_value] at hc'
  change Summable (Sum.elim _ _) at hc'
  have hl := hc'.comp_injective Sum.inl_injective
  have hr := hc'.comp_injective Sum.inr_injective
  change (∑' t, (jetKernelTreeContractedRootTerm G h K ζ t).value n a z) = _
  simp_rw [jetKernelTreeContractedRoot_value]
  exact hl.tsum_sum hr

/-- Joint convergence restricts to the two root roles. -/
theorem jetKernelTreeContractedRoot_summable_parts
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hc : ∀ n a z, Summable (fun t =>
      (jetKernelTreeContractedRootTerm G h K ζ t).value n a z)) :
    (∀ n a z, Summable (fun zi : G.selfDatum h × I =>
      ((G.self h zi.1 (K zi.2)).normalize ζ).value n a z)) ∧
    (∀ n a z, Summable (fun t =>
      (jetKernelTreeBranchingTerm G h K ζ t).value n a z)) := by
  have hh n a z := hc n a z
  simp_rw [jetKernelTreeContractedRoot_value] at hh
  exact ⟨fun n a z => (hh n a z).comp_injective Sum.inl_injective,
    fun n a z => (hh n a z).comp_injective Sum.inr_injective⟩

set_option backward.isDefEq.respectTransparency false in
/-- The complete signed contracted-root family sums to the actual beta
kernel. Only primitive shell control and the positive input mass are
used; joint convergence is a conclusion, not an assumption. -/
theorem jetKernelTreeContractedRootTerm_tsum_eq
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hεsmall : ε ≤ 1 / 96)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    JetKernel.tsum (jetKernelTreeContractedRootTerm (jetKernelCanonicalIntegration g) h K ζ) =
      (jetKernelCanonicalIntegration g).betaKernel h ζ (JetKernel.tsum K) := by
  let G := jetKernelCanonicalIntegration g
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hc := jetKernelTreeContractedRoot_coefficient_summable G h κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant ε ζ (S.oneStepEstimate ρ ε ζ hρ hεsmall)
    hκ hρ S.scale_pos hCs hζ hreserve K x hx hK
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  obtain ⟨hl, hr⟩ := jetKernelTreeContractedRoot_summable_parts G h K ζ hc
  have hself := jetKernelTree_selfPart_tsum_of_joint_summable g h κ ρ s c₁ cΓ S hρ K ζ
    (hK.trans_lt ENNReal.ofReal_lt_top) hl
  have hbranch := jetKernelTree_branchingPart_tsum_of_joint_summable g h κ ρ s c₁ cΓ S hρ K ζ
    (hK.trans_lt ENNReal.ofReal_lt_top) hr
  exact (jetKernelTreeContractedRoot_tsum_split G h K ζ hc).trans
    (congrArg₂ JetKernel.add hself hbranch)

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeContractedRoot_coefficient_summable`

```lean
theorem jetKernelTreeContractedRoot_coefficient_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hCs : 0 ≤ Cs)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    ∀ n a z, Summable (fun t => (jetKernelTreeContractedRootTerm G h K ζ t).value n a z)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContractedRoot_value`

```lean
theorem jetKernelTreeContractedRoot_value
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (t : JetKernelTreeContractedRootIndex G h I) :
    (jetKernelTreeContractedRootTerm G h K ζ t).value n a z =
      Sum.elim (fun zi : G.selfDatum h × I =>
        ((G.self h zi.1 (K zi.2)).normalize ζ).value n a z)
        (fun t => (jetKernelTreeBranchingTerm G h K ζ t).value n a z) t
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContractedRoot_tsum_split`

```lean
theorem jetKernelTreeContractedRoot_tsum_split
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hc : ∀ n a z, Summable (fun t =>
      (jetKernelTreeContractedRootTerm G h K ζ t).value n a z)) :
    JetKernel.tsum (jetKernelTreeContractedRootTerm G h K ζ) =
      (JetKernel.tsum (fun zi : G.selfDatum h × I =>
        (G.self h zi.1 (K zi.2)).normalize ζ)).add
      (JetKernel.tsum (jetKernelTreeBranchingTerm G h K ζ))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContractedRoot_summable_parts`

```lean
theorem jetKernelTreeContractedRoot_summable_parts
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hc : ∀ n a z, Summable (fun t =>
      (jetKernelTreeContractedRootTerm G h K ζ t).value n a z)) :
    (∀ n a z, Summable (fun zi : G.selfDatum h × I =>
      ((G.self h zi.1 (K zi.2)).normalize ζ).value n a z)) ∧
    (∀ n a z, Summable (fun t =>
      (jetKernelTreeBranchingTerm G h K ζ t).value n a z))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContractedRootTerm_tsum_eq`

```lean
theorem jetKernelTreeContractedRootTerm_tsum_eq
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hεsmall : ε ≤ 1 / 96)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    JetKernel.tsum (jetKernelTreeContractedRootTerm (jetKernelCanonicalIntegration g) h K ζ) =
      (jetKernelCanonicalIntegration g).betaKernel h ζ (JetKernel.tsum K)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
