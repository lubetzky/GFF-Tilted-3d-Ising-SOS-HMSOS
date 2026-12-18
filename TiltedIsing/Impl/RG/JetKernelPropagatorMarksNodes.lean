-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Interpolation nodes strictly inside the Cauchy disc -/

public section
namespace TiltedIsing.Impl.RG

/-- Arbitrarily many distinct real interpolation nodes in the half-disc. -/
@[expose] noncomputable def jetPropagatorMarkNodes (d : ℝ) (q : ℕ)
    (i : Fin (q + 1)) : ℂ :=
  (((i.val : ℝ) * (d⁻¹ / (2 * (q + 1 : ℕ)))) : ℝ)

/-- The nodes are distinct for every positive relative shell size. -/
theorem jetPropagatorMarkNodes_injective (d : ℝ) (q : ℕ) (hd : 0 < d) :
    Function.Injective (jetPropagatorMarkNodes d q) := by
  intro i j hij
  have hc : d⁻¹ / (2 * (q + 1 : ℕ)) ≠ 0 := by positivity
  have hh := Complex.ofReal_injective hij
  change (i.val : ℝ) * (d⁻¹ / (2 * (q + 1 : ℕ))) =
    (j.val : ℝ) * (d⁻¹ / (2 * (q + 1 : ℕ))) at hh
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ hc hh

/-- Every node lies in the closed disc used by doubled shell control. -/
theorem jetPropagatorMarkNodes_norm_le (d : ℝ) (q : ℕ) (hd : 0 < d)
    (i : Fin (q + 1)) : ‖jetPropagatorMarkNodes d q i‖ ≤ d⁻¹ := by
  have hden : (0 : ℝ) < 2 * (q + 1 : ℕ) := by positivity
  have hi : (i.val : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast i.isLt.le
  have hd' : 0 ≤ d⁻¹ := (inv_pos.mpr hd).le
  rw [jetPropagatorMarkNodes, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_right hi hd'
  nlinarith

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMarkNodes_injective`

```lean
theorem jetPropagatorMarkNodes_injective (d: ℝ) (q: ℕ) (hd: 0 < d):
 Function.Injective (jetPropagatorMarkNodes d q)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkNodes_norm_le`

```lean
theorem jetPropagatorMarkNodes_norm_le (d: ℝ) (q: ℕ) (hd: 0 < d)
 (i: Fin (q + 1)): ‖jetPropagatorMarkNodes d q i‖ ≤ d⁻¹
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
