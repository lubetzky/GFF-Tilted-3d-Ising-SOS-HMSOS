-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
import Mathlib.Tactic

/-! # Actual translated products of coordinate-jet low fields
 The anchor is a free complex-plane point;
relative lattice positions are inserted only in the product arguments.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The full product of low fields carrying a specified derivative word. -/
@[expose] noncomputable def jetTranslatedJetProduct {R : ℝ} {n : ℕ} {α : Fin n → Fin 4}
    (φ : (i : Fin n) → JetLowFunction R (α i)) (m : Fin n → JetMultiIndex)
    (b : ℂ) (x : Fin n → ℤ × ℤ) : ℂ :=
  ∏ i, ((φ i).jet (m i)).value (b + (⟨((x i).1 : ℝ), ((x i).2 : ℝ)⟩ : ℂ))

/-- A scale-independent bound in all positions and in the free anchor. -/
theorem jetTranslatedJetProduct_norm_le {R : ℝ} {n : ℕ} {α : Fin n → Fin 4}
    (φ : (i : Fin n) → JetLowFunction R (α i)) (m : Fin n → JetMultiIndex)
    (b : ℂ) (x : Fin n → ℤ × ℤ) :
    ‖jetTranslatedJetProduct φ m b x‖ ≤
      ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure := by
  rw [jetTranslatedJetProduct, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ((φ i).jet (m i)).norm_value_le _)

/-- The zero-jet product is the original product of actual low fields. -/
theorem jetTranslatedJetProduct_zero {R : ℝ} {n : ℕ} {α : Fin n → Fin 4}
    (φ : (i : Fin n) → JetLowFunction R (α i)) (b : ℂ) (x : Fin n → ℤ × ℤ) :
    jetTranslatedJetProduct φ (fun _ => JetMultiIndex.zero) b x =
      ∏ i, (φ i).value (b + (⟨((x i).1 : ℝ), ((x i).2 : ℝ)⟩ : ℂ)) := by
  simp only [jetTranslatedJetProduct, JetLowFunction.jet_zero]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetTranslatedJetProduct_norm_le`

```lean
theorem jetTranslatedJetProduct_norm_le {R: ℝ} {n: ℕ} {α : Fin n → Fin 4}
 (φ : (i: Fin n) → JetLowFunction R (α i)) (m: Fin n → JetMultiIndex)
 (b: ℂ) (x: Fin n → ℤ × ℤ):
 ‖jetTranslatedJetProduct φ m b x‖ ≤
 ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetTranslatedJetProduct_zero`

```lean
theorem jetTranslatedJetProduct_zero {R: ℝ} {n: ℕ} {α : Fin n → Fin 4}
 (φ : (i: Fin n) → JetLowFunction R (α i)) (b: ℂ) (x: Fin n → ℤ × ℤ):
 jetTranslatedJetProduct φ (fun _ => JetMultiIndex.zero) b x =
 ∏ i, (φ i).value (b + (⟨((x i).1 : ℝ), ((x i).2 : ℝ)⟩ : ℂ))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
