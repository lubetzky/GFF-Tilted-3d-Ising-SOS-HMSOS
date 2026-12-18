-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHardCoreExpansion

/-! # The unbounded interface positive-budget parent proposition -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open Filter Topology
open scoped ENNReal

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-! ## `prop:interface-positive-budget#component-expansion-finiteness`

```lean
def InterfacePositiveBudgetComponentExpansionFinitenessStatement
    (C t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1),
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ ∧
      1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
      Filter.Tendsto (fun J : ℕ =>
        interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
        Filter.atTop (nhds 0)
```

* `t₀ ≤ t` and the periods/reference binders occur in the source order.
* The equality is the full hard-core identity on the unbounded third-stage history carrier.
* The lower and upper bounds use the empty history and `N₀=(interfaceQuotientFaces ...).ncard`.
* The final clause is total-variation convergence of the `J`-cutoff law to the unbounded law.
* The constants `C,t₀` are shared with `eq:interface-positive-budget`.

The public node theorem statement is:

```lean
theorem interfacePositiveBudget_componentExpansion_finiteness :
  ∃ C t₀ : ℝ, 0 < C ∧
    InterfacePositiveBudgetComponentExpansionFinitenessStatement C t₀
```
-/
theorem interfacePositiveBudget_componentExpansion_finiteness :
    ∃ C t₀ : ℝ, 0 < C ∧
      InterfacePositiveBudgetComponentExpansionFinitenessStatement C t₀ := by
  obtain ⟨C, t₀, hC, hbudget⟩ := interfacePositiveBudget_statement
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  have hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    rw [interfacePositiveBudgetReferencePatch_coe]
  have hcoeff := hbudget t ht n Θ₁ Θ₂ φ hφ W hW
  have hupper := interfacePositiveBudgetFullFiberZ_le_of_component_bound C t φ hφ hcoeff
  have hfinite : interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hexpansion : interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
      interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ :=
    (interfacePositiveBudgetFullFiberZ_eq_componentSum t φ hφ).trans
      (interfacePositiveBudget_hardCore_component_expansion t)
  exact ⟨hexpansion,
    interfacePositiveBudgetFullFiberZ_ge_one t φ hφ,
    hupper,
    interfacePositiveBudgetCutoffTV_tendsto_zero hφ t hfinite⟩

/-! ## `prop:interface-positive-budget`

```lean
def InterfacePositiveBudgetPropStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
      (∀ (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
        (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
        (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
          ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))) ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ ∧
      1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
      Filter.Tendsto (fun J : ℕ =>
        interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
        Filter.atTop (nhds 0)
```

* `C,t₀`, inverse temperature, periods, reference, and its monotonicity appear in source order.
* The first conjunct is the coefficient bound on each finite quotient-face patch `W`.
* The equality is the unbounded full-fiber component expansion.
* The next two clauses are `1 ≤ Z ≤ exp(εᶦ_t N₀)` with `N₀` the quotient-face count.
* The last clause is total-variation convergence of cutoff laws on the unbounded carrier.
* The rate and threshold are those of the uniform coefficient bound.

The public node theorem statement is:

```lean
theorem interfacePositiveBudget_prop : InterfacePositiveBudgetPropStatement
```
-/
theorem interfacePositiveBudget_prop : InterfacePositiveBudgetPropStatement := by
  obtain ⟨C, t₀, hC, hbudget⟩ := interfacePositiveBudget_statement
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ
  have hpatchBound := hbudget t ht n Θ₁ Θ₂ φ hφ
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  have hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    rw [interfacePositiveBudgetReferencePatch_coe]
  have hcoeff := hpatchBound W hW
  have hupper := interfacePositiveBudgetFullFiberZ_le_of_component_bound C t φ hφ hcoeff
  have hfinite : interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hexpansion : interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
      interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ :=
    (interfacePositiveBudgetFullFiberZ_eq_componentSum t φ hφ).trans
      (interfacePositiveBudget_hardCore_component_expansion t)
  exact ⟨hpatchBound,
    hexpansion,
    interfacePositiveBudgetFullFiberZ_ge_one t φ hφ,
    hupper,
    interfacePositiveBudgetCutoffTV_tendsto_zero hφ t hfinite⟩

end TiltedIsing.Impl.Interface

end
