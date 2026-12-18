-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranchingAll
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelfAll
import Mathlib.Tactic

/-! # The actual jet-kernel carrier

Canonical physical primitive data, exact engineering
comparison, and the branching and contracted one-input datum sums.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The one-step estimates on the actual canonical color contractions. The assumptions
are exactly primitive differentiated Gram and weighted shell-row bounds,
positive scales/constants, and the standing small-history threshold.
Both clauses quantify over all algebraic input kernels, including zero
and infinite input norms. No contracted-output estimate is assumed. -/
theorem jetKernelOneStep_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : JetKernelOneStepPairingData p) (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hε : ε ≤ (1 / 96 : ℝ))
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s) :
    JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ jetKernelOneStepSelfConstant ε ζ
      JetKernelOneStepColorDatum JetKernelOneStepCanonicalSelfIndex
      (JetKernel.oneStepColorContraction g) (JetKernel.oneStepCanonicalSelf g) := by
  intro hζ hreserve
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
    linarith
  have hreserve' : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have hcost : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (2 * ‖ζ‖) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 2 * ‖ζ‖), ← Real.sqrt_eq_rpow]
      simp only [one_div]
    rw [hcost] at hreserve
    exact hreserve
  constructor
  · intro r hr V
    cases r with
    | zero => omega
    | succ r =>
        simpa only [one_div, inv_pow] using
          jetKernelOneStep_canonical_branching_estimate hr g A B κ ρ s c₁ cΓ ζ
            hρ hκ hs hc₁ hcΓ hne hreserve' hg hA hB hgs hgl V
  · intro V
    exact jetKernelOneStep_canonical_self_estimate g A B κ ρ s c₁ cΓ ε ζ
      hρ hκ hs hc₁.le hcΓ hε hζ hreserve' hg hA hB hgs hgl V

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_oneStepNormEstimate`

```lean
theorem jetKernelOneStep_oneStepNormEstimate
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (g: JetKernelOneStepPairingData p) (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ)
 (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
 (hε : ε ≤ (1 / 96 : ℝ))
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s):
 JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ jetKernelOneStepSelfConstant ε ζ
 JetKernelOneStepColorDatum JetKernelOneStepCanonicalSelfIndex
 (JetKernel.oneStepColorContraction g) (JetKernel.oneStepCanonicalSelf g)
```

Quantifiers: `p,H,g,A,B,κ,ρ,s,c₁,cΓ,ε,ζ` precede every input kernel in the interface.
Scale/constant hypotheses: `hρ,hκ,hs,hc₁,hcΓ`; the small-history threshold is `hε`.
G2 representation: `hg`; differentiated row bounds: `hA,hB`, for all actual jet labels and lattice positions.
G1: `hgs,hgl`, for both endpoint derivative labels, with the original weighted lattice counting measure.
History normalization and reserve: the first two implications inside `OneStepNormEstimate`; no output bound is assumed.
Branching conclusion: the first clause of `OneStepNormEstimate`, with actual canonical color operators and normalization inside `pretrimNorm`.
Contracted one-input conclusion: its second clause, with `JetKernelOneStepCanonicalSelfIndex`; `pairs_pos` proves carry is excluded.
Constant scope: shell and scale constants are fixed before all input kernels, input degrees and canonical data.
-/
