-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCanonicalEnvelope
public import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import Mathlib.Tactic

/-!
# Normal convergence jointly in arity and selected data
 This is a common envelope for the one-step
series, including all complete degrees, colors, selections and arities.
It is independent of theta and requires no marked tree estimate.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The whole branching datum envelope has the quadratic bound.
This proves normal convergence of the one-step branching series. -/
theorem jetPropagatorMarkCanonicalEnvelope_normal_branching
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (κ ρ s c₁ cΓ x : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hx : 0 ≤ x)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let u := fun t : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
      jetPropagatorMarkCanonicalEnvelope t.2 (fun _ => V) κ ρ s c₁ cΓ ζ
    Summable u ∧ (∑' t, ENNReal.ofReal (u t)) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  dsimp only
  have hfinite : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  have hreal : (V.normAt κ ρ s).toReal ≤ x :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq (ENNReal.toReal_ofReal hx)
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg hc₁ hcΓ.le
  have hb : (∑' t : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2),
      ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope t.2 (fun _ => V) κ ρ s c₁ cΓ ζ)) ≤
        ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
    rw [ENNReal.tsum_sigma']
    apply le_trans _ (jetBranchingSeries_le (c₁ / cΓ) x hlam hx hsmall)
    apply ENNReal.tsum_le_tsum
    intro r
    have hh := jetPropagatorMarkCanonicalEnvelope_branching_mass_le (r := r + 1)
      (by omega) κ ρ s c₁ cΓ ζ hρ hs hc₁ hcΓ hreserve (fun _ => V) (fun _ => hfinite)
    simp only [show r + 1 + 1 = r + 2 from by omega,
      show r + 1 + 1 - 1 = r + 1 from by omega,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
    apply hh.trans
    rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hp := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal (r + 2)
    have hm := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ 4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
    simpa only [one_div, inv_pow] using hm
  have hn (t : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)) :
      0 ≤ jetPropagatorMarkCanonicalEnvelope t.2 (fun _ => V) κ ρ s c₁ cΓ ζ := by
    dsimp [jetPropagatorMarkCanonicalEnvelope, jetPropagatorMarkDatumEnvelope,
      JetKernelOneStepColorDatum.inputMass]
    positivity
  refine ⟨?_, hb⟩
  have hh := ENNReal.summable_toReal (hb.trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [ENNReal.toReal_ofReal (hn _)] using hh

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMarkCanonicalEnvelope_normal_branching`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_normal_branching
 {p: Fin 2 → ℝ × ℝ} (V: JetKernel p)
 (κ ρ s c₁ cΓ x: ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hx: 0 ≤ x)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hV: V.normAt κ ρ s ≤ ENNReal.ofReal x) (hsmall: (c₁ / cΓ) * x ≤ 1):
 let u := fun t: Σ r: ℕ, JetKernelOneStepColorDatum (r + 2) =>
 jetPropagatorMarkCanonicalEnvelope t.2 (fun _ => V) κ ρ s c₁ cΓ ζ
 Summable u ∧ (∑' t, ENNReal.ofReal (u t)) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
