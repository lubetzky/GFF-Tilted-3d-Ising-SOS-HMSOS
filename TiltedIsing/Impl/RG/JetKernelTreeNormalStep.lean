-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeLocalFamily
public import TiltedIsing.Impl.RG.JetKernelTreeTrimmedSum
public import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import Mathlib.Tactic

/-!
# Positive branching mass with all child choices expanded

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The input family is not summed into a kernel before applying the norm.
Every ordered tuple of child trees, every arity and every vertex datum
occurs in the positive sum. The only input mass inequality is the
induction hypothesis at the preceding scale.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- All higher-input root choices for a fixed family of child trees. -/
abbrev JetKernelTreeBranchingIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I : Type*) :=
  Σ r : ℕ, G.branchingDatum h (r + 2) × (Fin (r + 2) → I)

/-- The actual signed root term, before root trimming. -/
@[expose] noncomputable def jetKernelTreeBranchingTerm {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) {I : Type*}
    (K : I → JetKernel p) (ζ : ℂ) (t : JetKernelTreeBranchingIndex G h I) :
    JetKernel p :=
  ((G.branching h (t.1 + 2) t.2.1 (fun i => K (t.2.2 i))).smul
    ((Nat.factorial (t.1 + 2) : ℂ)⁻¹)).normalize ζ

/-- The complete expanded branching family has quadratic positive
mass. This is stronger than bounding the norm of the signed vertex
sum. `hA` is exactly the datum-summed estimate, and `hK` is only the child mass bound. -/
theorem jetKernelTreeBranchingTerm_sum_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeBranchingTerm G h K ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  unfold JetKernelTreeBranchingIndex jetKernelTreeBranchingTerm
  rw [ENNReal.tsum_sigma']
  apply le_trans _ (jetBranchingSeries_le (c₁ / cΓ) x hlam hx hsmall)
  apply ENNReal.tsum_le_tsum
  intro r
  rw [ENNReal.tsum_prod']
  have hb := jetKernelTree_branching_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
    hA hζ hreserve (r + 2) (by omega) (fun _ => I) (fun _ => K)
  simp only [show r + 2 - 1 = r + 1 from by omega,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  exact hb.trans (mul_le_mul le_rfl (pow_le_pow_left' hK (r + 2)) bot_le bot_le)

/-- Applying the trimming estimate separately to every expanded branching term
retains the quadratic mass bound. The same trimming constant is used
for the whole family and does not depend on any child index. -/
theorem jetKernelTreeBranchingTerm_sum_trimmedNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR : ℝ) (ζ : ℂ) (D : InfraredShellData)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, ((jetKernelTreeBranchingTerm G h K ζ t).trim D (h + 1)).normAt
      κ ρ (s / 2)) ≤ ENNReal.ofReal cR *
        ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  calc
    _ ≤ ∑' t, ENNReal.ofReal cR *
        (jetKernelTreeBranchingTerm G h K ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_le_tsum (fun t => htrim _)
    _ = ENNReal.ofReal cR * ∑' t,
        (jetKernelTreeBranchingTerm G h K ζ t).pretrimNorm κ ρ s :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right
      (jetKernelTreeBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
        hA hζ hreserve K x hx hK hlam hsmall) _

/-- A numerical bound on the expanded mass gives absolute convergence
of every coefficient jointly in arity, datum and ordered child choices.
This does not exchange the tree sums with the internal contraction sum. -/
theorem jetKernelTreeBranchingTerm_coefficient_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ) :
    Summable (fun t => (jetKernelTreeBranchingTerm G h K ζ t).value (n + 2) a y) := by
  apply JetKernel.coefficient_summable_of_sum_pretrimNorm_lt_top _ κ ρ s hκ hρ hs
    _ n a y
  exact (jetKernelTreeBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve K x hx hK hlam hsmall).trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeBranchingTerm_sum_pretrimNorm_le`

```lean
theorem jetKernelTreeBranchingTerm_sum_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeBranchingTerm G h K ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeBranchingTerm_sum_trimmedNorm_le`

```lean
theorem jetKernelTreeBranchingTerm_sum_trimmedNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR : ℝ) (ζ : ℂ) (D : InfraredShellData)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, ((jetKernelTreeBranchingTerm G h K ζ t).trim D (h + 1)).normAt
      κ ρ (s / 2)) ≤ ENNReal.ofReal cR *
        ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeBranchingTerm_coefficient_summable`

```lean
theorem jetKernelTreeBranchingTerm_coefficient_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {I : Type*} (K : I → JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ) :
    Summable (fun t => (jetKernelTreeBranchingTerm G h K ζ t).value (n + 2) a y)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
