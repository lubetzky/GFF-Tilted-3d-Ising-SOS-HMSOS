-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedLabels

/-! # Numerical physical marked envelopes

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The actual absolute overlap insertion is split by
its thin-labelled tile mass. The collection budget is derived, and the
history scales turn enhancement extraction into β^(3/10) decay.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- An ineligible output has no witness; this proves the source support
restriction before any thin/fat allocation (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem periodicMarkedWitnessesIn_eq_empty_of_ineligible {n Θ₁ Θ₂ : ℕ+}
    (K β : ℝ) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (hU : PeriodicBlackAnchored U)
    (hineligible : root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
      (U.card : ℝ) < max (s : ℝ) (historyBudget β)) :
    periodicMarkedWitnessesIn K β root s U = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro W hW
  obtain ⟨hsub,hmem,hroot,hsize⟩ := Finset.mem_filter.mp hW
  have hsub := Finset.mem_powerset.mp hsub
  have hb := (markedWitnessFamily_properties hmem).1
  rw [periodicTilePattern_card_black (fun e he => hU e (hsub he))] at hb
  rcases hineligible with h | h
  · exact h (periodicPatternSupport_mono hsub hroot)
  · have hcard : (W.card : ℝ) ≤ U.card := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hs : (s : ℝ) ≤ W.card := Nat.cast_le.mpr hsize
    exact (not_lt_of_ge (max_le (hs.trans hcard) (hb.trans hcard))) h

/-- The allocated coefficients vanish outside the source root and size restriction. -/
theorem periodicMarked_parts_vanish {n Θ₁ Θ₂ : ℕ+}
    (K β : ℝ) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (hU : PeriodicBlackAnchored U)
    (hineligible : root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
      (U.card : ℝ) < max (s : ℝ) (historyBudget β)) :
    periodicMarkedThinCoefficient K β ρ hR root s U = 0 ∧
      periodicMarkedFatCoefficient K β ρ hR root s U = 0 := by
  have he := periodicMarkedWitnessesIn_eq_empty_of_ineligible K β root s U hU hineligible
  have hl : periodicMarkedLabels K β ρ root s U = ∅ := by
    unfold periodicMarkedLabels
    rw [he]
    exact Finset.sigma_eq_empty.mpr (by simp)
  simp only [periodicMarkedThinCoefficient,periodicMarkedFatCoefficient,hl,
    Finset.filter_empty,Finset.sum_empty,and_self]

/-- `lem:marked-union-envelopes#numerical-bounds`, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
The common thin exponent and merged errors are chosen before all volumes,
roots and thresholds; actual physical coefficients supply every summand. -/
theorem markedUnionEnvelopes_numericalBounds (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c η : ℝ) (e : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
          (U : Finset (PeriodicTile n Θ₁ Θ₂)), PeriodicBlackAnchored U →
          historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
          periodicMarkedCoefficient K β ρ hR root s U =
            periodicMarkedThinCoefficient K β ρ hR root s U +
              periodicMarkedFatCoefficient K β ρ hR root s U ∧
          0 ≤ periodicMarkedThinCoefficient K β ρ hR root s U ∧
          0 ≤ periodicMarkedFatCoefficient K β ρ hR root s U ∧
          periodicMarkedThinCoefficient K β ρ hR root s U ≤
            Real.exp (-c * β ^ (3 / 10 : ℝ) * U.card) ∧
          periodicMarkedFatCoefficient K β ρ hR root s U ≤ Real.exp (e β * U.card) ∧
          ((root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
            (U.card : ℝ) < max (s : ℝ) (historyBudget β)) →
              periodicMarkedThinCoefficient K β ρ hR root s U = 0 ∧
                periodicMarkedFatCoefficient K β ρ hR root s U = 0) := by
  obtain ⟨c,η,ε,a,hc,hη,hε,ha,he,h⟩ := markedUnionEnvelopes_markedCollectionBudget K hK
  let e := markedCollectionError ε a
  refine ⟨c / 4,η,e,by positivity,hη,he,?_⟩
  filter_upwards [h,markedThinExponent_of_errorLimit he hc,eventually_ge_atTop (0 : ℝ)]
    with β hβ hthin hβ0
  obtain ⟨hR,hβ⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s U hU hsys
  have hA : 0 ≤ c * β ^ (2 / 5 : ℝ) := mul_nonneg hc.le (Real.rpow_nonneg hβ0 _)
  obtain ⟨hs,ht0,hf0,ht,hf⟩ := periodicMarked_split_of_enhancedBound K β ρ hR root s U
    (c * β ^ (2 / 5 : ℝ)) (e β) hA (hβ n Θ₁ Θ₂ ρ root s U hU hsys)
  refine ⟨hs,ht0,hf0,ht.trans ?_,hf,?_⟩
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hthin (Nat.cast_nonneg U.card)
    nlinarith
  · exact periodicMarked_parts_vanish K β ρ hR root s U hU

end
end TiltedIsing.Impl.RG

/-!
## `lem:marked-union-envelopes#numerical-bounds`

```lean
theorem markedUnionEnvelopes_numericalBounds (K: ℝ) (hK: 0 ≤ K):
 ∃ (c η : ℝ) (e: ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto e atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)), PeriodicBlackAnchored U →
 historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
 periodicMarkedCoefficient K β ρ hR root s U =
 periodicMarkedThinCoefficient K β ρ hR root s U +
 periodicMarkedFatCoefficient K β ρ hR root s U ∧
 0 ≤ periodicMarkedThinCoefficient K β ρ hR root s U ∧
 0 ≤ periodicMarkedFatCoefficient K β ρ hR root s U ∧
 periodicMarkedThinCoefficient K β ρ hR root s U ≤
 Real.exp (-c * β ^ (3 / 10 : ℝ) * U.card) ∧
 periodicMarkedFatCoefficient K β ρ hR root s U ≤ Real.exp (e β * U.card) ∧
 ((root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
 (U.card: ℝ) < max (s: ℝ) (historyBudget β)) →
 periodicMarkedThinCoefficient K β ρ hR root s U = 0 ∧
 periodicMarkedFatCoefficient K β ρ hR root s U = 0)
```

* Fixed source witness family: K,hK (the enlarged constant).
* The physical coefficients are the actual nonnegative mixed thin/fat activities;
 `periodicMarkedCoefficient` is their full absolute overlap insertion at zero enhancement.
* The finite label set records W, the unordered support-disjoint overlapping family F,
 the exact reconstruction W∪⋃P=U, and a subset T⊆F of thin-labelled patterns.
* The two defined allocated coefficients use the source test
 `historyThinThreshold β * U.card ≤ periodicMarkedLabelMass j` and its complement.
* Split and nonnegativity: the first three conjunctions; no assumed split appears.
* Thin conclusion: exp(-c β^(3/10)|U|), the fourth conjunct.
* Fat conclusion: exp(eβ|U|), the fifth conjunct, with `Tendsto e ...`.
* Common Aβ, δβ, ζβ and collection budgets: derived internally from
 `markedUnionEnvelopes_markedCollectionBudget` and the activity-sum node;
 `markedThinExponent_of_errorLimit` discharges the history-scale exponent calculation.
* Constants c,η and e are independent of n,reference choices,root,s,U.
* `PeriodicBlackAnchored U` is the source black-endpoint encoding condition for tiles.
* Both parts vanish unless root∈S(U) and |U|≥max(s,Bβ): the final implication.
* The inequality covers every black-anchored U, hence also every connected partial matching.
* The radius/systole condition is the standing sufficiently-large n regime; no contractibility assumption occurs.
* Setting ρ to `canonicalPeriodicReference fallback` includes every extendable coefficient pattern,
 rather than restricting the coefficient universe to one common tiling.
* The subsequent geometric support-count node is NOT asserted by this numerical declaration.
-/
