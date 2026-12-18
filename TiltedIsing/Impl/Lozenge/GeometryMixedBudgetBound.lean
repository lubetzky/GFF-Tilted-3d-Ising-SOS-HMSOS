-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedBudgetSet
public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarSplit

/-!
# The positive-budget bound for all mixed summands

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Dropping the connected-overlap and
exact-union tests only enlarges the positive compatible-support gas.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

theorem positiveBudgetSum_eq_tsum (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (β : ℝ) :
    positiveBudgetSum β h W = ∑' F : Finset (Finset Square),
      if BudgetCompatible F ∧ (∀ D ∈ F, IsBudgetSupport h W D)
      then ∏ D ∈ F, defectActivity β h D else 0 := by
  let S := (budgetSupports h W).powerset.filter BudgetCompatible
  have hm (F : Finset (Finset Square)) : F ∈ S ↔
      BudgetCompatible F ∧ ∀ D ∈ F, IsBudgetSupport h W D := by
    simp only [S,Finset.mem_filter,Finset.mem_powerset,Finset.subset_iff,mem_budgetSupports]
    exact and_comm
  symm
  calc
    _ = ∑ F ∈ S, if BudgetCompatible F ∧ (∀ D ∈ F, IsBudgetSupport h W D)
          then ∏ D ∈ F, defectActivity β h D else 0 := by
      apply tsum_eq_sum
      intro F hF
      exact if_neg (fun hf => hF ((hm F).mpr hf))
    _ = positiveBudgetSum β h W := by
      apply Finset.sum_congr rfl
      intro F hF
      exact if_pos ((hm F).mp hF)

theorem mixedCoefficient_le_positiveBudgetSum (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    mixedCoefficient φ β hR P ≤ positiveBudgetSum β (TiltedIsing.columnHeight φ.spin)
      (patternBudgetSet φ P) := by
  rw [positiveBudgetSum_eq_tsum]
  unfold mixedCoefficient
  apply ENNReal.tsum_le_tsum
  intro F
  by_cases hF : IsPlanarMixedSummand φ β hR P F
  · have hc : BudgetCompatible F := by
      intro D hD E hE hne x hx y hy
      have hh := hF.2.2.1 hD hE hne
      constructor
      · intro he
        exact hh ⟨x,hx,y,hy,Or.inl he⟩
      · intro ha
        exact hh ⟨x,hx,y,hy,Or.inr ha⟩
    have ha := fun D hD => mixedSummand_isBudgetSupport φ β hR P F hF D hD
    simp only [if_pos hF, if_pos (And.intro hc ha)]
    apply Finset.prod_le_prod'
    intro D hD
    exact hmsosDefectActivity_le φ β D
  · simp only [hF,ite_false]
    exact bot_le

/-- `prop:mixed-envelopes#fat-bound`, the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The constants
are absolute, chosen before the reference and pattern. In fact the
same bound holds for the full coefficient. -/
theorem mixedEnvelopes_fatBound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (φ : PlanarFootprintReference) (hR : 2 ≤ historyRadius β)
        (P : Finset (HexVertex × HexVertex)), (P : Set _) ⊆ φ.tiling →
      mixedFatCoefficient φ β hR P ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) := by
  obtain ⟨C,β₀,hC,hbound⟩ := positiveBudget
  refine ⟨C,β₀,hC,?_⟩
  intro β hβ φ hR P hP
  apply (mixedFatCoefficient_le φ β hR P).trans
  apply (mixedCoefficient_le_positiveBudgetSum φ β hR P).trans
  simpa only [patternBudgetSet_card φ P hP] using
    hbound (TiltedIsing.columnHeight φ.spin) (patternBudgetSet φ P) β hβ

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:mixed-envelopes#fat-bound`

```lean
theorem mixedEnvelopes_fatBound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (φ : PlanarFootprintReference) (hR : 2 ≤ historyRadius β)
        (P : Finset (HexVertex × HexVertex)), (P : Set _) ⊆ φ.tiling →
      mixedFatCoefficient φ β hR P ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card))
```

* Absolute constants and temperature threshold: `∃ C β₀`, with `0 < C`, before `∀ β` and before every reference and pattern.
* Sufficiently large inverse temperature: `β₀ ≤ β`.
* Every source pattern in a monotone tiling: `φ`, `P`, and `(P : Set _) ⊆ φ.tiling`; connectedness is not needed for this stronger bound.
* History-scale radius regime: `hR`, required to type the source enlargement; no geometric estimate is assumed.
* The actual fat coefficient, summing all allocated decompositions: `mixedFatCoefficient φ β hR P`.
* Source conclusion: `≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card))`.
* Both the actual W=P budget-set correspondence and its cardinality equality are proved in `GeometryMixedBudgetSet`.
-/
