-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ActivitiesBudgetSum

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped Classical

private theorem budget_family_bound (β β₀ : ℝ) (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h)))
    (hactivity : ∀ (β : ℝ) (h : Square → ℤ) (D : Finset Square),
      β₀ ≤ β → D.Nonempty → SqStarConnected (D : Set Square) →
      defectActivity β h D ≤ ENNReal.ofReal
        (2 * Real.exp (2 * Real.exp (-β / 64) *
          (arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) : ℝ) -
          β * (D.card : ℝ))))
    (hβ : β₀ ≤ β) (F : Finset (Finset Square))
    (hF : BudgetCompatible F) (hallowed : ∀ D ∈ F, IsBudgetSupport h W D) :
    (∏ D ∈ F, defectActivity β h D) ≤ ENNReal.ofReal
      (Real.exp (36 * Real.exp (-β / 64) * W.card) *
        ∏ D ∈ F, (2 * Real.exp (-β * (D.card : ℝ)))) := by
  let t := Real.exp (-β / 64)
  let a : Finset Square → ℝ := fun D =>
    arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp)
  let b : Finset Square → ℝ := fun D =>
    2 * Real.exp (2 * t * a D - β * D.card)
  have hb (D : Finset Square) : 0 ≤ b D := by positivity [b]
  have hprod : (∏ D ∈ F, defectActivity β h D) ≤ ENNReal.ofReal (∏ D ∈ F, b D) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun D _ => hb D)]
    apply Finset.prod_le_prod'
    intro D hD
    exact hactivity β h D hβ (hallowed D hD).1 (hallowed D hD).2.1
  have hsplit (D : Finset Square) :
      b D = Real.exp (2 * t * a D) * (2 * Real.exp (-β * D.card)) := by
    dsimp [b]
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  have htotal : (∑ D ∈ F, a D) ≤ 18 * (W.card : ℝ) := by
    dsimp [a]
    exact_mod_cast compatible_arrows_sum_le h W F hF hallowed
  have hexp : Real.exp (∑ D ∈ F, 2 * t * a D) ≤
      Real.exp (36 * t * W.card) := by
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    have ht : 0 ≤ 2 * t := by positivity [t]
    nlinarith [mul_le_mul_of_nonneg_left htotal ht]
  apply hprod.trans
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  exact mul_le_mul_of_nonneg_right hexp (by positivity)

/-- The compatible gas is bounded by the unrestricted product, then by its exponential
support-energy sum (the proof of Proposition 2.14 [`prop:positive-budget`]). The factor 36 comes from eighteen
possible incident neighborhoods and the factor 2 in the activity gradient. -/
theorem positiveBudget_gasBound :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (h : Square → ℤ)
      (W : Finset (ReferencePlaquette (sosSpin h))), β₀ ≤ β →
      positiveBudgetSum β h W ≤ ENNReal.ofReal
        (Real.exp (36 * Real.exp (-β / 64) * W.card) *
          ∏ D ∈ budgetSupports h W, (1 + 2 * Real.exp (-β * (D.card : ℝ)))) ∧
      positiveBudgetSum β h W ≤ ENNReal.ofReal
        (Real.exp (36 * Real.exp (-β / 64) * W.card +
          2 * ∑ D ∈ budgetSupports h W, Real.exp (-β * (D.card : ℝ)))) := by
  obtain ⟨β₀, hactivity⟩ := activities
  refine ⟨β₀, ?_⟩
  intro β h W hβ
  let S := budgetSupports h W
  let A := S.powerset.filter BudgetCompatible
  let c := Real.exp (36 * Real.exp (-β / 64) * W.card)
  let w : Finset Square → ℝ := fun D => 2 * Real.exp (-β * (D.card : ℝ))
  have hreal : (∑ F ∈ A, c * ∏ D ∈ F, w D) ≤
      c * ∏ D ∈ S, (1 + w D) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro F hF hFA
    positivity [c, w]
  have hgas : positiveBudgetSum β h W ≤
      ENNReal.ofReal (c * ∏ D ∈ S, (1 + w D)) := by
    calc
      _ ≤ ∑ F ∈ A, ENNReal.ofReal (c * ∏ D ∈ F, w D) := by
        apply Finset.sum_le_sum
        intro F hF
        obtain ⟨hFS, hFconn⟩ := Finset.mem_filter.mp hF
        have hsub : F ⊆ S := Finset.mem_powerset.mp hFS
        exact budget_family_bound β β₀ h W hactivity hβ F hFconn
          (fun D hD => (mem_budgetSupports h W D).mp (hsub hD))
      _ = ENNReal.ofReal (∑ F ∈ A, c * ∏ D ∈ F, w D) :=
        (ENNReal.ofReal_sum_of_nonneg (fun F _ => by positivity [c, w])).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  refine ⟨hgas, hgas.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hprod : (∏ D ∈ S, (1 + w D)) ≤ Real.exp (∑ D ∈ S, w D) :=
    Real.prod_one_add_le_exp_sum S (fun D => by positivity [w])
  calc
    c * ∏ D ∈ S, (1 + w D) ≤ c * Real.exp (∑ D ∈ S, w D) :=
      mul_le_mul_of_nonneg_left hprod (by positivity [c])
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      simp only [w, S, ← Finset.mul_sum]

/-- The positive one-step fiber-budget bound, including the empty family and allowing
neighborhood overlaps (Proposition 2.14 [`prop:positive-budget`]). Both constants are absolute. -/
theorem positiveBudget :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ (h : Square → ℤ)
      (W : Finset (ReferencePlaquette (sosSpin h))) (β : ℝ), β₀ ≤ β →
      positiveBudgetSum β h W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * W.card)) := by
  obtain ⟨β₁, hgas⟩ := positiveBudget_gasBound
  obtain ⟨C, β₂, hC, hsupport⟩ := budgetSupportWeight_bound
  refine ⟨36 + C, max (max β₁ β₂) 0, by linarith, ?_⟩
  intro h W β hβ
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₂ : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ0 : 0 ≤ β := (le_max_right _ _).trans hβ
  apply ((hgas β h W hβ₁).2).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have htail := hsupport h W β hβ₂
  have he : Real.exp (-β) ≤ Real.exp (-β / 64) := Real.exp_le_exp.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left he hC.le
  have hhh := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg W.card)
  nlinarith

end TiltedIsing.Impl.Tetris

end

/-!
# Positive-budget statements

All declarations are in `TiltedIsing.Impl.Tetris`.

## `prop:positive-budget#gas-bound` (the proof of Proposition 2.14 [`prop:positive-budget`]) — `positiveBudget_gasBound`

```lean
theorem positiveBudget_gasBound:
 ∃ β₀ : ℝ, ∀ (β : ℝ) (h: Square → ℤ)
 (W: Finset (ReferencePlaquette (sosSpin h))), β₀ ≤ β →
 positiveBudgetSum β h W ≤ ENNReal.ofReal
 (Real.exp (36 * Real.exp (-β / 64) * W.card) *
 ∏ D ∈ budgetSupports h W, (1 + 2 * Real.exp (-β * (D.card: ℝ)))) ∧
 positiveBudgetSum β h W ≤ ENNReal.ofReal
 (Real.exp (36 * Real.exp (-β / 64) * W.card +
 2 * ∑ D ∈ budgetSupports h W, Real.exp (-β * (D.card: ℝ))))
```

- Absolute activity threshold: `∃ β₀` before temperature, reference height, and W.
- SOS reference: `(h: Square → ℤ)`, interpreted by `sosSpin h`.
- Finite reference plaquette set: `(W: Finset (ReferencePlaquette (sosSpin h)))`.
- Temperature hypothesis: `β₀ ≤ β`.
- Compatible supported families: `positiveBudgetSum β h W` sums the products of the
 activities over the compatible subsets of `budgetSupports h W`.
- Support restriction: `IsBudgetSupport` requires every physical reference plaquette
 incident to D† to belong to W; `ReferenceIncident` uses both transverse endpoints.
- Compatibility: `BudgetCompatible` requires distinct supports to be disjoint and
 non-star-adjacent. It imposes no disjointness on their neighborhoods.
- Empty family: the empty subset is in the filtered powerset; its product is one.
- First conclusion: factor `exp(36 exp(-β/64) |W|)` times the product over allowed D.
- Second conclusion: the same gradient factor and `2 ∑_D exp(-β |D|)` inside one exponential.
- Eighteen-neighborhood incidence: `compatible_referenceIncidence_le`; physical arrow
 occurrences are injected into reference plaquettes by `budgetArrowBond_inj`.
- All products and sums are finite by `budgetSupports_finite`.

## `prop:positive-budget` (Proposition 2.14 [`prop:positive-budget`]) — `positiveBudget`

```lean
theorem positiveBudget:
 ∃ C β₀ : ℝ, 0 < C ∧ ∀ (h: Square → ℤ)
 (W: Finset (ReferencePlaquette (sosSpin h))) (β : ℝ), β₀ ≤ β →
 positiveBudgetSum β h W ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * W.card))
```

- Absolute constants: `∃ C β₀ : ℝ` precedes every reference datum.
- Positive C: `0 < C`.
- Every reference SOS height and finite set of its physical reference plaquettes: `h` and `W`.
- Every sufficiently large inverse temperature: `β` with `β₀ ≤ β`.
- Sum, support restriction, compatibility, empty family and neighborhood overlaps:
 exactly the same `positiveBudgetSum` and definitions as in the gas-bound statement above.
- Conclusion: `exp(C exp(-β/64) |W|)`, compared in ENNReal to preserve the meaning of
 the activity before its finiteness is proved.
- Rooted support bound: `budgetSupportWeight_bound` applies the `supportCount`.

## Remaining source nodes

`prop:positive-budget#compatible-family` is not declared here. The definition of
compatibility and the gas bound are complete, but the identification with the actual
preimage partition function still needs the full polymer-factorization bijection and
excess additivity. The `Polymer.lean` currently gives support identities only.

`prop:sos-mixed-envelopes#thin-bound` and `#low-excess-minimum` are not declared as
source results. A module not included in this release proves the algebraic splitting, half-temperature
bound, conditional coefficient-budget implication, and conditional minimum-excess size
implication. Their actual application needs the component-history carrier and carried
footprint of Proposition 3.19 [`prop:sos-positive-expansion`], and the single-coefficient budget eq. (3.21) [`eq:sos-single-coefficient-budget`]. The only previously proved SOS file is `Sos/FiberPartition.lean`; it supplies the truncated fiber sum, not
component coefficients. The rooted-pattern-count node is already proved in `Lozenge`.
 -/
