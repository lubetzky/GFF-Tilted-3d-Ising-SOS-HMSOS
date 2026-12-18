-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.MarkBudget

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite positive marking of perturbed interface histories -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

noncomputable section

variable {C₀ : ℕ} (F : InterfaceContactFamily C₀) (β : ℝ)
  (w : Option F.Sector) (I : Finset (F.Plaquette w))

/-- The contact predicate, complemented for negative coefficients (Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). -/
def interfacePerturbedMarkIndicator (x : F.Label w) : ℝ :=
  if 0 ≤ contactActivity F β w x then contactIndicator F w x I
  else 1 - contactIndicator F w x I

/-- The probability of including a contact label conditional on the reconstructed interface
(Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). -/
def interfacePerturbedMarkProbability (x : F.Label w) : ℝ :=
  (1 - Real.exp (-|contactActivity F β w x|)) * interfacePerturbedMarkIndicator F β w I x

/-- Naming the same cylinder by a different matching transports the Bernoulli parameter along
the label equivalence. Both the mark predicate and the contact activity are preserved. -/
theorem interfacePerturbedMarkProbability_sameCylinder (U : InterfacePerturbation C₀)
    (β : ℝ) (s s' : U.family.Sector)
    (hΓ : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (J : Finset (U.family.Plaquette (some s))) (x : U.family.Label (some s)) :
    let e := interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
      U.auxiliaryPlaquetteEquiv s s' hΓ
    interfacePerturbedMarkProbability U.family β (some s') (J.map e.toEmbedding)
        (U.sameCylinder s s' hΓ x) =
      interfacePerturbedMarkProbability U.family β (some s) J x := by
  classical
  intro e
  let y := U.sameCylinder s s' hΓ x
  have hcontact :
      (∃ p, p ∈ J.map e.toEmbedding ∧ p ∈ U.family.carrier (some s') y) ↔
        ∃ q, q ∈ J ∧ q ∈ U.family.carrier (some s) x := by
    constructor
    · rintro ⟨p, hp, hc⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q', hq', he⟩ := (U.sameCylinder_carrier s s' hΓ x (e q)).mp hc
      have hqq' : q = q' := e.injective he
      subst q'
      exact ⟨q, hq, hq'⟩
    · rintro ⟨q, hq, hc⟩
      exact ⟨e q, Finset.mem_map.mpr ⟨q, hq, rfl⟩,
        (U.sameCylinder_carrier s s' hΓ x (e q)).mpr ⟨q, hc, rfl⟩⟩
  have hactivity : contactActivity U.family β (some s') y =
      contactActivity U.family β (some s) x := by
    simp only [contactActivity, y, U.sameCylinder_coefficient, U.sameCylinder_mass]
  simp only [interfacePerturbedMarkProbability, interfacePerturbedMarkIndicator,
    show U.sameCylinder s s' hΓ x = y from rfl, hactivity, contactIndicator, hcontact]

/-- The positive marked-history weight at eq. (6.33) [`eq:interface-perturbed-positive-mark-weight`]. The history enters by its excess
and reconstructed plaquette set. The decoration is a set of labels, so each label occurs once,
including when several different labels have the same carrier. -/
def interfacePerturbedPositiveMarkedHistoryWeight (E : ℝ) (M : Finset (F.Label w)) : ℝ :=
  Real.exp (-β * E) *
    ∏ x ∈ M, interfacePositiveMarkWeight F β w x * interfacePerturbedMarkIndicator F β w I x

/-- The finite-list marking identities of the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]. Summing the marked weights gives
the original history weight up to the common prefactor. The normalized decoration has the
point probabilities of independent Bernoulli choices for the labels in the list. -/
theorem interfacePerturbedPositiveMarks_finiteList [DecidableEq (F.Label w)]
    (J : Finset (F.Label w)) (E : ℝ) :
    (∀ x : F.Label w, Real.exp (contactActivity F β w x * contactIndicator F w x I) =
      Real.exp (min (contactActivity F β w x) 0) *
        (1 + interfacePositiveMarkWeight F β w x *
          interfacePerturbedMarkIndicator F β w I x)) ∧
    Real.exp (-β * E + ∑ x ∈ J, contactActivity F β w x * contactIndicator F w x I) =
      (∏ x ∈ J, Real.exp (min (contactActivity F β w x) 0)) *
        ∑ M ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E M ∧
    (∀ M ⊆ J,
      interfacePerturbedPositiveMarkedHistoryWeight F β w I E M /
          (∑ N ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E N) =
        (∏ x ∈ M, interfacePerturbedMarkProbability F β w I x) *
          ∏ x ∈ J \ M, (1 - interfacePerturbedMarkProbability F β w I x)) := by
  let a := contactActivity F β w
  let h := fun x => contactIndicator F w x I
  let χ := interfacePerturbedMarkIndicator F β w I
  let b := fun x => interfacePositiveMarkWeight F β w x * χ x
  let p := interfacePerturbedMarkProbability F β w I
  have hχ (x : F.Label w) : χ x = 0 ∨ χ x = 1 := by
    classical
    dsimp [χ, interfacePerturbedMarkIndicator, contactIndicator]
    split_ifs <;> norm_num
  have hfactor (x : F.Label w) :
      Real.exp (a x * h x) = Real.exp (min (a x) 0) * (1 + b x) := by
    classical
    dsimp only [a, h, b, χ, interfacePerturbedMarkIndicator, interfacePositiveMarkWeight,
      contactIndicator]
    split_ifs with hI ha hn
    all_goals first
      | simp [abs_of_nonneg ha, min_eq_right ha]
      | simp [abs_of_neg (lt_of_not_ge ha), min_eq_left (lt_of_not_ge ha).le]
      | simp [abs_of_nonneg hn, min_eq_right hn]
      | simp [abs_of_neg (lt_of_not_ge hn), min_eq_left (lt_of_not_ge hn).le,
          ← Real.exp_add]
  have hbase (x : F.Label w) : 0 < 1 + b x := by
    rcases hχ x with hx | hx
    · simp [b, hx]
    · have heq : 1 + b x = Real.exp |a x| := by
        simp [b, hx, interfacePositiveMarkWeight, a]
      rw [heq]
      exact Real.exp_pos _
  have hp (x : F.Label w) : p x = b x / (1 + b x) := by
    change (1 - Real.exp (-|a x|)) * χ x = b x / (1 + b x)
    rcases hχ x with hx | hx
    · simp [b, hx]
    · have heq : b x = Real.exp |a x| - 1 := by
        simp [b, hx, interfacePositiveMarkWeight, a]
      rw [hx, mul_one, heq, Real.exp_neg]
      field_simp [(Real.exp_pos |a x|).ne']
      ring
  have hsum :
      (∑ M ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E M) =
        Real.exp (-β * E) * ∏ x ∈ J, (1 + b x) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    rfl
  refine ⟨hfactor, ?_, ?_⟩
  · rw [hsum]
    change Real.exp (-β * E + ∑ x ∈ J, a x * h x) = _
    rw [Real.exp_add, Real.exp_sum]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    ring
  · intro M hMJ
    rw [hsum]
    change (Real.exp (-β * E) * ∏ x ∈ M, b x) /
        (Real.exp (-β * E) * ∏ x ∈ J, (1 + b x)) =
      (∏ x ∈ M, p x) * ∏ x ∈ J \ M, (1 - p x)
    have hcomplement (x : F.Label w) : 1 - p x = 1 / (1 + b x) := by
      rw [hp]
      field_simp [(hbase x).ne']
      ring
    simp_rw [hcomplement, hp, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [mul_div_mul_left _ _ (Real.exp_pos _).ne', div_mul_div_comm,
      mul_one, mul_comm (∏ x ∈ M, (1 + b x)), Finset.prod_sdiff hMJ]

end

end TiltedIsing.Impl.Interface

/-!
## Statements

### `eq:interface-perturbed-positive-mark-weight` (eq. (6.33) [`eq:interface-perturbed-positive-mark-weight`])

```lean
def interfacePerturbedPositiveMarkedHistoryWeight (E : ℝ) (M : Finset (F.Label w)) : ℝ :=
  Real.exp (-β * E) *
    ∏ x ∈ M, interfacePositiveMarkWeight F β w x * interfacePerturbedMarkIndicator F β w I x
```

* `F β w I` name the contact family, inverse temperature, cylinder sector and actual reconstructed
  interface. `E` is the history excess.
* `M : Finset (F.Label w)` records each selected label once. Distinct labels with repeated
  carriers are still distinct members.
* `interfacePositiveMarkWeight` is `exp |a_β(X)| - 1`. The indicator is the contact indicator
  for nonnegative activity and its complement for negative activity.
* The result is the Boltzmann factor times the product of the marked factors.

### `lem:interface-perturbed-positive-marks#finite-list-marking` (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`])

```lean
theorem interfacePerturbedPositiveMarks_finiteList [DecidableEq (F.Label w)]
    (J : Finset (F.Label w)) (E : ℝ) :
    (∀ x : F.Label w, Real.exp (contactActivity F β w x * contactIndicator F w x I) =
      Real.exp (min (contactActivity F β w x) 0) *
        (1 + interfacePositiveMarkWeight F β w x *
          interfacePerturbedMarkIndicator F β w I x)) ∧
    Real.exp (-β * E + ∑ x ∈ J, contactActivity F β w x * contactIndicator F w x I) =
      (∏ x ∈ J, Real.exp (min (contactActivity F β w x) 0)) *
        ∑ M ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E M ∧
    (∀ M ⊆ J,
      interfacePerturbedPositiveMarkedHistoryWeight F β w I E M /
          (∑ N ∈ J.powerset, interfacePerturbedPositiveMarkedHistoryWeight F β w I E N) =
        (∏ x ∈ M, interfacePerturbedMarkProbability F β w I x) *
          ∏ x ∈ J \ M, (1 - interfacePerturbedMarkProbability F β w I x))
```

* The parameters `F β w I` and `E` are as above. `J` is an arbitrary finite list of distinct
  contact labels on that cylinder. Decidable equality is for finset operations.
* The first conjunct gives the single-label identity, including the negative-activity case.
* The second conjunct sums the displayed marked weight over all subsets of `J`. The prefactor
  depends only on the labels and their activities, so cancels when normalizing over histories.
* The third conjunct gives the normalized conditional mass of every outcome `M ⊆ J`.
  The two products are the Bernoulli successes and failures, with success probability
  `(1 - exp (-|a_β(X)|)) * χ_X`. They give independence of the inclusion choices.
-/
