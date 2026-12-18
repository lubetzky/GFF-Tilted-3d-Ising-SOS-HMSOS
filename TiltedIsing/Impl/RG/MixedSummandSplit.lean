-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedFatContainment

/-!
# The source mixed-coefficient split

Eq. (3.9) [`eq:mixed-coefficient`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The activities can be the actual
HMSOS activities or any restriction thereof. Both parts sum all their
decompositions and retain only the underlying pattern as their argument.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The full nonnegative mixed coefficient of eq. (3.9) [`eq:mixed-coefficient`] on the
quotient carrier. Its geometric summation restrictions are those
of `IsPeriodicMixedSummand`. -/
def periodicMixedCoefficient {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
    if IsPeriodicMixedSummand φ B L R hR P F then ∏ D ∈ F, z D else 0

/-- The thin part keeps exactly the summands with good mass at least
dβ|P|, including equality, as specified in the proof of Proposition 3.12 [`prop:mixed-envelopes`]. -/
def periodicMixedThinCoefficient {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
    if IsPeriodicMixedSummand φ B L R hR P F ∧
        d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B
    then ∏ D ∈ F, z D else 0

/-- `prop:mixed-envelopes#summand-split`, the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Every
contributing family belongs to exactly one part according to its good
mass, and summing gives c=cᵗ+cᶠ. This holds also for infinite sums:
there is no summability, positivity-of-a-term or finite-volume premise. -/
theorem mixedEnvelopes_summandSplit {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      IsPeriodicMixedSummand φ B L R hR P F →
      (d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B ∨
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card) ∧
      ¬ (d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card)) ∧
    periodicMixedCoefficient φ z B L R hR P =
      periodicMixedThinCoefficient φ z B L R d hR P + periodicMixedFatCoefficient φ z B L R d hR P := by
  constructor
  · intro F _
    exact ⟨le_or_gt _ _, (fun h => not_lt_of_ge h.1 h.2)⟩
  · unfold periodicMixedCoefficient periodicMixedThinCoefficient periodicMixedFatCoefficient
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro F
    by_cases hF : IsPeriodicMixedSummand φ B L R hR P F
    · by_cases hq : d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B
      · simp only [hF, hq, not_lt.mpr hq, and_self, and_false, ite_true, ite_false, add_zero]
      · simp only [hF, hq, lt_of_not_ge hq, and_false, and_self, ite_true, ite_false, zero_add]
    · simp only [hF, false_and, ite_false, add_zero]

end
end TiltedIsing.Impl.RG

/-!
## `prop:mixed-envelopes#summand-split`

```lean
theorem mixedEnvelopes_summandSplit {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      IsPeriodicMixedSummand φ B L R hR P F →
      (d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B ∨
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card) ∧
      ¬ (d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card)) ∧
    periodicMixedCoefficient φ z B L R hR P =
      periodicMixedThinCoefficient φ z B L R d hR P + periodicMixedFatCoefficient φ z B L R d hR P
```

* Fixed reference, inverse-temperature scales, and activities: `φ`, `z`, `B L R d`, `hR`; the theorem allows every d and hence its prescribed value dβ.
* Each source pattern: `P`.
* Each contributing defect family: `∀ F`, `IsPeriodicMixedSummand ... P F`; this predicate is the literal compatible-family/connected-overlap/union restriction of the mixed coefficient.
* Good footprint mass with multiplicity: `periodicMixedGoodMass φ (fun D : F => D.val) B`.
* Thin allocation, including equality: `d * P.card ≤ ...`.
* Fat allocation, strict inequality: `... < d * P.card`.
* Exhaustive and disjoint allocation: the disjunction and the following negated conjunction.
* The coefficients sum all their decompositions: the second conclusion, `periodicMixedCoefficient = periodicMixedThinCoefficient + periodicMixedFatCoefficient`.
* Both parts are nonnegative: their codomain is `ENNReal`. The proof works for the unrestricted sums as well as all finite activity restrictions; no summability premise is added.

-/
