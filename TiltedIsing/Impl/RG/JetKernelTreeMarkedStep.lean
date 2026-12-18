-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeMarkedBranching
public import TiltedIsing.Impl.RG.JetKernelTreePositiveRecursion
import Mathlib.Tactic

/-!
# One positive marked step on the reduced family

The unmarked inputs are charged by their positive tree mass.
Carry, self-contraction, and every possible branching position of the
mark are kept as separate signed kernels before norms are summed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The three possible root roles above a distinguished irrelevant child. -/
abbrev JetKernelTreeMarkedStepIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I J : Type) :=
  J ⊕ ((G.selfDatum h × J) ⊕ JetKernelTreeMarkedBranchingIndex G h I J)

/-- The actual signed kernels for one step above a distinguished child. -/
@[expose] noncomputable def jetKernelTreeMarkedStepTerm
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    {I J : Type} (K : I → JetKernel p) (M : J → JetKernel p) (ζ : ℂ) :
    JetKernelTreeMarkedStepIndex G h I J → JetKernel p :=
  Sum.elim (fun j => (M j).normalize ζ)
    (Sum.elim (fun aj => ((G.self h aj.1 (M aj.2)).normalize ζ).trim D (h + 1))
      (fun t => (jetKernelTreeMarkedBranchingTerm G h K M ζ t).trim D (h + 1)))

/-- The one-step, trimming and carry bounds give the tangent factor before absorption. No norm
of a signed sum occurs on the right; x and m bound positive masses. -/
theorem jetKernelTreeMarkedStepTerm_sum_normAt_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε cR x m : ℝ) (ζ : ℂ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) (hεsmall : ε ≤ 1 / 96)
    (hcR : 0 ≤ cR) (hCs : 0 ≤ Cs)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I J : Type} (K : I → JetKernel p) (M : J → JetKernel p)
    (hMrel : ∀ j, (M j).IsIrrelevant) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hM : (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeMarkedStepTerm G D h K M ζ t).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal ((jetFlowCarryDecay + 4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2 +
        4 * cR * (c₁ / cΓ) * x) * m) := by
  have hc := (jetKernelTree_carry_sum M hMrel ζ (hζ.trans hεsmall)
    κ ρ s hκ hρ hs).trans (mul_le_mul_right hM _)
  have hs' := jetKernelTree_trimmed_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
    hA hζ hreserve D h (ENNReal.ofReal cR) htrim M
  have hs'' : (∑' aj : G.selfDatum h × J,
      (((G.self h aj.1 (M aj.2)).normalize ζ).trim D (h + 1)).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal cR *
        (ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal m) := by
    rw [ENNReal.tsum_prod']
    exact hs'.trans (mul_le_mul_right (mul_le_mul_right hM _) _)
  have hb : (∑' t, ((jetKernelTreeMarkedBranchingTerm G h K M ζ t).trim D (h + 1)).normAt
      κ ρ (s / 2)) ≤ ENNReal.ofReal cR * ENNReal.ofReal (4 * (c₁ / cΓ) * x * m) := by
    calc
      _ ≤ ∑' t, ENNReal.ofReal cR *
          (jetKernelTreeMarkedBranchingTerm G h K M ζ t).pretrimNorm κ ρ s :=
        ENNReal.tsum_le_tsum (fun t => htrim _)
      _ = _ := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right
        (jetKernelTreeMarkedBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ Cs ε ζ
          hA hζ hreserve K M x m hx hm hK hM hlam hsmall) _
  unfold jetKernelTreeMarkedStepTerm
  rw [ENNReal.summable.tsum_sum ENNReal.summable,
    ENNReal.summable.tsum_sum ENNReal.summable]
  apply (add_le_add hc (add_le_add hs'' hb)).trans
  change ENNReal.ofReal jetFlowCarryDecay * ENNReal.ofReal m + _ ≤ _
  have hcarry : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  rw [← ENNReal.ofReal_mul hcarry,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Cs * (Real.sqrt cΓ / ρ) ^ 2),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_mul hcR,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [jetFlowCarryDecay]
  ring_nf
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeMarkedStepTerm_sum_normAt_le`

```lean
theorem jetKernelTreeMarkedStepTerm_sum_normAt_le
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData) (h: ℕ)
 (κ ρ s c₁ cΓ Cs ε cR x m: ℝ) (ζ : ℂ)
 (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs: 0 < s) (hεsmall: ε ≤ 1 / 96)
 (hcR: 0 ≤ cR) (hCs: 0 ≤ Cs)
 (hA: G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
 (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (htrim: ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
 ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
 {I J: Type} (K: I → JetKernel p) (M: J → JetKernel p)
 (hMrel: ∀ j, (M j).IsIrrelevant) (hx: 0 ≤ x) (hm: 0 ≤ m)
 (hK: (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
 (hM: (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m)
 (hlam: 0 ≤ c₁ / cΓ) (hsmall: (c₁ / cΓ) * x ≤ 1):
 (∑' t, (jetKernelTreeMarkedStepTerm G D h K M ζ t).normAt κ ρ (s / 2)) ≤
 ENNReal.ofReal ((jetFlowCarryDecay + 4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2 +
 4 * cR * (c₁ / cΓ) * x) * m)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
