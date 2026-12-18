-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitCore
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Total variation in the `ℓ¹` convention against suprema over events

`jointLimitTV` (the `ℓ¹` distance of atom masses used in the annealed hypothesis of
Lemma 6.7 [`lem:joint-limit`]) is at most twice the supremum of
differences of probabilities of events. This fixes the factor between the event convention of the
locality estimates (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) and the `ℓ¹` convention of the joint-limit lemma.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl

/-- If two probability mass functions on a countable discrete space differ by at most `b` on every
event, their `ℓ¹` distance is at most `2 * b`. -/
theorem jointLimitTV_toMeasure_le_two_mul {O : Type*} [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (P Q : PMF O) (b : ℝ)
    (h : ∀ E : Set O, |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤ b) :
    jointLimitTV P.toMeasure Q.toMeasure ≤ 2 * b := by
  classical
  have hP : ∀ a, P.toMeasure.real {a} = (P a).toReal := fun a => by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  have hQ : ∀ a, Q.toMeasure.real {a} = (Q a).toReal := fun a => by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  have sP : Summable (fun a => (P a).toReal) := ENNReal.summable_toReal P.tsum_coe_ne_top
  have sQ : Summable (fun a => (Q a).toReal) := ENNReal.summable_toReal Q.tsum_coe_ne_top
  have hmass (R : PMF O) (E : Set O) : (R.toOuterMeasure E).toReal = ∑' a, E.indicator (fun a => (R a).toReal) a := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
    · congr 1
      ext a
      by_cases ha : a ∈ E <;> simp [Set.indicator, ha]
    · intro a
      by_cases ha : a ∈ E <;> simp [Set.indicator, ha, R.apply_ne_top]
  let S : Set O := {a | Q a ≤ P a}
  have hdS : Summable (fun a => S.indicator (fun a => (P a).toReal - (Q a).toReal) a) :=
    (sP.sub sQ).indicator S
  have hdSc : Summable (fun a => Sᶜ.indicator (fun a => (P a).toReal - (Q a).toReal) a) :=
    (sP.sub sQ).indicator Sᶜ
  have e1 : ∑' a, S.indicator (fun a => (P a).toReal - (Q a).toReal) a =
      (P.toOuterMeasure S).toReal - (Q.toOuterMeasure S).toReal := by
    rw [hmass, hmass, ← (sP.indicator S).tsum_sub (sQ.indicator S)]
    congr 1
    ext a
    by_cases ha : a ∈ S <;> simp [Set.indicator, ha]
  have e2 : ∑' a, Sᶜ.indicator (fun a => (P a).toReal - (Q a).toReal) a =
      (P.toOuterMeasure Sᶜ).toReal - (Q.toOuterMeasure Sᶜ).toReal := by
    rw [hmass, hmass, ← (sP.indicator Sᶜ).tsum_sub (sQ.indicator Sᶜ)]
    congr 1
    ext a
    by_cases ha : a ∈ Sᶜ <;> simp [Set.indicator, ha]
  have hpt : ∀ a, |P.toMeasure.real {a} - Q.toMeasure.real {a}| =
      S.indicator (fun a => (P a).toReal - (Q a).toReal) a -
        Sᶜ.indicator (fun a => (P a).toReal - (Q a).toReal) a := by
    intro a
    rw [hP, hQ]
    by_cases ha : a ∈ S
    · have hle : (Q a).toReal ≤ (P a).toReal :=
        (ENNReal.toReal_le_toReal (Q.apply_ne_top a) (P.apply_ne_top a)).2 ha
      simp [Set.indicator, ha, abs_of_nonneg (sub_nonneg.2 hle)]
    · have hlt : (P a).toReal < (Q a).toReal :=
        (ENNReal.toReal_lt_toReal (P.apply_ne_top a) (Q.apply_ne_top a)).2 (not_le.1 ha)
      simp [Set.indicator, ha, abs_of_neg (sub_neg.2 hlt)]
  unfold jointLimitTV
  rw [tsum_congr hpt, hdS.tsum_sub hdSc, e1, e2]
  have h1 := h S
  have h2 := h Sᶜ
  have := (abs_le.1 h1).2
  have := (abs_le.1 h2).1
  linarith

end TiltedIsing.Impl
end

/-!
## Statement — `jointLimitTV_toMeasure_le_two_mul`

Source use: conversion between the event total variation of `prop:interface-perturbed-conditional-locality`
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) and the `ℓ¹` convention of the annealed hypothesis of `lem:joint-limit` (Lemma 6.7 [`lem:joint-limit`]).
Lean statement: for PMFs `P Q` on a countable discrete `O` and a real `b` with
`|P(E) - Q(E)| ≤ b` for every `E ⊆ O`, `jointLimitTV P.toMeasure Q.toMeasure ≤ 2 * b`.
No premise beyond the stated one; `b` is arbitrary (no sign hypothesis is needed).
-/
