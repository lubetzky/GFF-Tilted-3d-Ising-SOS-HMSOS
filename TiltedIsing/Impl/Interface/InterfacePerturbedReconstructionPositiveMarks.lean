-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionMarkBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionMarkLaw

/-! # Positive contact marks on perturbed interface histories -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The finite-list marginal and the normalized law of each decoration, Lemma 6.20 [`lem:interface-perturbed-positive-marks`].
The history is represented by its excess and reconstructed interface. -/
def InterfacePerturbedFiniteMarking {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (β : ℝ) (w : Option F.Sector) : Prop :=
  ∀ [DecidableEq (F.Label w)] (J : Finset (F.Label w))
    (I : Finset (F.Plaquette w)) (E : ℝ),
    Real.exp (-β * E + ∑ x ∈ J, contactActivity F β w x * contactIndicator F w x I) =
      (∏ x ∈ J, Real.exp (min (contactActivity F β w x) 0)) *
        ∑ M ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E M ∧
    (∀ M ⊆ J,
      interfacePerturbedPositiveMarkedHistoryWeight F β w I E M /
          (∑ N ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E N) =
        (∏ x ∈ M, interfacePerturbedMarkProbability F β w I x) *
          ∏ x ∈ J \ M, (1 - interfacePerturbedMarkProbability F β w I x))

/-- The all-label conditional law and its restriction to marks touching finitely many changed
faces, Lemma 6.20 [`lem:interface-perturbed-positive-marks`]; the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]. -/
def InterfacePerturbedAllLabelMarking {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (β : ℝ) (w : Option F.Sector) : Prop :=
  ∀ I : Finset (F.Plaquette w),
    (∀ x : F.Label w, interfacePerturbedAllLabelMarks F β w I {m | m x = true} =
      ENNReal.ofReal (interfacePerturbedMarkProbability F β w I x)) ∧
    iIndepFun (fun x (m : F.Label w → Bool) => m x)
      (interfacePerturbedAllLabelMarks F β w I) ∧
    (∀ D : Finset (F.Plaquette w),
      ∀ᵐ m ∂interfacePerturbedAllLabelMarks F β w I,
        {x | m x = true ∧ ∃ p ∈ D, p ∈ F.carrier w x}.Finite)

/-- A pointwise form of the supremum bound for positive marks, eq. (6.34) [`eq:interface-perturbed-positive-mark-budget`]. -/
def InterfacePerturbedAnchoredMarkBudget {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (β c₀ C c : ℝ) (w : Option F.Sector) : Prop := by
  classical
  exact ∀ p : F.Plaquette w,
      (∑' x, if p ∈ F.carrier w x then
        ENNReal.ofReal (interfacePositiveMarkWeight F β w x *
          Real.exp (c₀ * β * (F.mass w x : ℝ))) else 0) ≤
        ENNReal.ofReal (C * Real.exp (-c * β))

/-- Positive marking of the perturbed interface contact functional, Lemma 6.20 [`lem:interface-perturbed-positive-marks`]. -/
theorem interfacePerturbedPositiveMarks {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    (∀ (β : ℝ) (w : Option U.family.Sector), InterfacePerturbedFiniteMarking U.family β w) ∧
    ∃ c₀ C c β₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ w : Option U.family.Sector,
        InterfacePerturbedAllLabelMarking U.family β w ∧
        InterfacePerturbedAnchoredMarkBudget U.family β c₀ C c w := by
  refine ⟨fun β w _ J I E => (interfacePerturbedPositiveMarks_finiteList U.family β w I J E).2,
    ?_⟩
  obtain ⟨C, c, T₁, hC, hc, hbudget⟩ :=
    interfacePerturbedPositiveMarkBudget_of_lt_quarter U (1 / 8) (by norm_num)
  obtain ⟨T₂, hfinite⟩ := interfacePerturbedAllLabelMarks_ae_finite U
  refine ⟨1 / 8, C, c, max T₁ T₂, by norm_num, hC, hc, fun β hβ w => ⟨?_, ?_⟩⟩
  · exact fun I => ⟨interfacePerturbedAllLabelMarks_coordinate U.family β w I,
      interfacePerturbedAllLabelMarks_independent U.family β w I,
      hfinite β ((le_max_right _ _).trans hβ) w I⟩
  · exact hbudget β ((le_max_left _ _).trans hβ) w

/-- The weighted anchored mark budget in eq. (6.34) [`eq:interface-perturbed-positive-mark-budget`]. -/
theorem interfacePerturbedPositiveMarkBudget {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ c₀ C c β₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ w : Option U.family.Sector, InterfacePerturbedAnchoredMarkBudget U.family β c₀ C c w := by
  obtain ⟨c₀, C, c, β₀, hc₀, hC, hc, hβ⟩ := (interfacePerturbedPositiveMarks U).2
  exact ⟨c₀, C, c, β₀, hc₀, hC, hc, fun β h w => (hβ β h w).2⟩

/-!
## Statement for `lem:interface-perturbed-positive-marks`

```lean
theorem interfacePerturbedPositiveMarks {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    (∀ (β : ℝ) (w : Option U.family.Sector), InterfacePerturbedFiniteMarking U.family β w) ∧
    ∃ c₀ C c β₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ w : Option U.family.Sector,
        InterfacePerturbedAllLabelMarking U.family β w ∧
        InterfacePerturbedAnchoredMarkBudget U.family β c₀ C c w
```

* `U` supplies the cylinder contact family from Definition 3.27 [`def:interface-perturbation`].
* The first conjunct ranges over every finite label set, reconstructed interface and excess.
  Its first equality gives the marginal weight times a history-independent prefactor.
  Its second equality gives independent Bernoulli probabilities conditional on that history.
* The finite decoration is a set of labels, so equal carriers do not identify distinct labels.
* `InterfacePerturbedAllLabelMarking` uses the probability measure on all label coordinates.
  It gives the individual Bernoulli probabilities, independence, and almost sure finiteness
  of marks meeting each prescribed finite change set.
* `InterfacePerturbedAnchoredMarkBudget` bounds the sum at every plaquette, giving the
  supremum bound with some positive reserved exponent. The threshold is in the standing
  large inverse-temperature regime of the contact estimates, Definition 3.27 [`def:interface-perturbation`]; the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`].

## Statement for `eq:interface-perturbed-positive-mark-budget`

```lean
theorem interfacePerturbedPositiveMarkBudget {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ c₀ C c β₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ w : Option U.family.Sector, InterfacePerturbedAnchoredMarkBudget U.family β c₀ C c w
```

* The admissible perturbation supplies the carrier and mass of each label and its weight.
* The constants and threshold are chosen once, before the inverse temperature and cylinder.
* The conclusion is the uniform pointwise bound at every anchoring face, equivalent to
  the supremum in the display. The reserved mass exponent is positive.
-/

end TiltedIsing.Impl.Interface
