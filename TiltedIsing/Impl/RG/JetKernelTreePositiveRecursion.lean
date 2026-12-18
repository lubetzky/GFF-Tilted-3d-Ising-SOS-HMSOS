-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
public import TiltedIsing.Impl.RG.JetKernelSharpScalar
import Mathlib.Tactic

/-!
# The positive trimmed-root recursion

Local carries and contracted local one-child terms have zero trimmed
output. This module constructs the remaining families explicitly and
estimates their mass before any signed sum. Identification with all
canonical trees, including their zero terms, is a separate obligation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Carry, contracted irrelevant child, or branching with all local and
irrelevant child choices. This is an index of terms, not a norm bound. -/
abbrev JetKernelTreePositiveStepIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I : Type*) :=
  I ⊕ ((G.selfDatum h × I) ⊕
    JetKernelTreeBranchingIndex G h (JetKernelTreeLocalIndex ⊕ I))

/-- The actual signed kernel of each surviving trimmed-root term. -/
@[expose] noncomputable def jetKernelTreePositiveStepTerm {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    {I : Type*} (K : I → JetKernel p) (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ) :
    JetKernelTreePositiveStepIndex G h I → JetKernel p :=
  Sum.elim (fun i => (K i).normalize ζ)
    (Sum.elim (fun ai => ((G.self h ai.1 (K ai.2)).normalize ζ).trim D (h + 1))
      (fun t => (jetKernelTreeBranchingTerm G h
        (jetKernelTreeInputFamily s l K) ζ t).trim D (h + 1)))

/-- The next positive tree mass obeys the sharp one-step recursion.
All sums over data and child choices are explicit. The input condition
`hK` bounds the preceding family, rather than the norm of its sum.
The hypotheses are the one-step, trimming and carry bounds and the prescribed local bound. -/
theorem jetKernelTreePositiveStepTerm_sum_normAt_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR i : ℝ) (l : JetLocalCoefficients) (ζ : ℂ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 96) (hcR : 0 ≤ cR) (hCs : 0 ≤ Cs)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (hI : ∀ t, (K t).IsIrrelevant)
    (hi : 0 ≤ i) (hK : (∑' t, (K t).normAt κ ρ s) ≤ ENNReal.ofReal i)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) (hlam : 0 ≤ c₁ / cΓ)
    (hsmall : (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ≤ 1) :
    (∑' t, (jetKernelTreePositiveStepTerm G D h K s l ζ t).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal (((jetFlowCarryDecay +
        4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2) * i) +
          2 * cR * (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ^ 2) := by
  let L := (6 * ρ ^ 2 + ρ ^ 4) * ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcarry : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  have hinput : (∑' t, (jetKernelTreeInputFamily s l K t).normAt κ ρ s) ≤
      ENNReal.ofReal (L + i) := by
    apply (jetKernelTreeInputFamily_sum_normAt_le s l K κ ρ ε hs hε hnu hv hq).trans
    exact (add_le_add le_rfl hK).trans_eq (ENNReal.ofReal_add hL hi).symm
  have hc := (jetKernelTree_carry_sum K hI ζ (hζ.trans hεsmall) κ ρ s hκ hρ hs).trans
    (mul_le_mul_right hK _)
  have hself := jetKernelTree_trimmed_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
    hA hζ hreserve D h (ENNReal.ofReal cR) htrim K
  have hb := jetKernelTreeBranchingTerm_sum_trimmedNorm_le G h κ ρ s c₁ cΓ Cs ε cR ζ D
    hA hζ hreserve htrim (jetKernelTreeInputFamily s l K) (L + i)
    (add_nonneg hL hi) hinput hlam hsmall
  have hself' : (∑' t : G.selfDatum h × I,
      (((G.self h t.1 (K t.2)).normalize ζ).trim D (h + 1)).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal cR *
        (ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal i) := by
    rw [ENNReal.tsum_prod']
    exact hself.trans (mul_le_mul_right (mul_le_mul_right hK _) _)
  rw [ENNReal.summable.tsum_sum ENNReal.summable,
    ENNReal.summable.tsum_sum ENNReal.summable]
  apply le_trans (add_le_add hc (add_le_add hself' hb))
  change ENNReal.ofReal jetFlowCarryDecay * ENNReal.ofReal i + _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ jetFlowCarryDecay),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Cs * (Real.sqrt cΓ / ρ) ^ 2),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_mul hcR,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [L]
  ring_nf
  rfl

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreePositiveStepTerm_sum_normAt_le`

```lean
theorem jetKernelTreePositiveStepTerm_sum_normAt_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR i : ℝ) (l : JetLocalCoefficients) (ζ : ℂ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 96) (hcR : 0 ≤ cR) (hCs : 0 ≤ Cs)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (hI : ∀ t, (K t).IsIrrelevant)
    (hi : 0 ≤ i) (hK : (∑' t, (K t).normAt κ ρ s) ≤ ENNReal.ofReal i)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) (hlam : 0 ≤ c₁ / cΓ)
    (hsmall : (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ≤ 1) :
    (∑' t, (jetKernelTreePositiveStepTerm G D h K s l ζ t).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal (((jetFlowCarryDecay +
        4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2) * i) +
          2 * cR * (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ^ 2)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
