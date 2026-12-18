-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedSixClasses
public import TiltedIsing.Impl.Lozenge.TorusCardinality
public import TiltedIsing.Impl.Sos.HistoryScales
public import Mathlib.MeasureTheory.Measure.Real

/-! # The averaged reconstruction-witness tail

The event uses every
nonempty connected bad support, including supports of zero activity.
The probability law is arbitrary; stationarity is not required.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- The possible bad reconstruction witnesses through a triangle. No sampled-fiber or positive-activity condition is imposed.
The proof `hR` types the deterministic enlargement in its scale regime. -/
def hmsosReconstructionWitnessEvent {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ) :
    Set (PeriodicFootprintReference n Θ₁ Θ₂) :=
  {φ | ∃ D : Finset (TransverseTorus n Θ₁ Θ₂),
    D.Nonempty ∧ PeriodicSupportConnected D ∧ periodicFootprintBad φ (historyBudget β) D ∧
      x ∈ periodicPatternSupport n Θ₁ Θ₂
        (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR) ∧
      s ≤ (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR).card}

/-- The triangle average `α_n(s)`. The reference
carrier retains its full height lift, so this definition applies directly
to any law of periodic reference surfaces. -/
def hmsosWitnessAlpha {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) (s : ℝ) : ℝ :=
  (2 * (torusArea n Θ₁ Θ₂ : ℝ))⁻¹ *
    ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal

/-- §6.3.1 [`sec:hmsos-reconstruction`]: the denominator is exactly twice
`N₀ = n(n+Θ₁+Θ₂)` and the sum is over elementary triangles. -/
theorem hmsosWitnessAlpha_node {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (s : ℝ) (hs : 1 ≤ s) :
    hmsosWitnessAlpha β hR ν s =
      (1 / (2 * ((n : ℝ) * ((n : ℝ) + (Θ₁ : ℝ) + (Θ₂ : ℝ))))) *
        ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
          (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal := by
  simp only [hmsosWitnessAlpha, torusArea, Nat.cast_mul, Nat.cast_add, one_div]

/-- There are exactly `2N₀` elementary reference triangles. -/
theorem hmsosReferenceTriangles_card (n Θ₁ Θ₂ : ℕ+) :
    Fintype.card (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
      2 * torusArea n Θ₁ Θ₂ := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ((DiagonalTorus n Θ₁ Θ₂) × Bool) = _
  rw [Nat.card_prod, diagonalTorus_card]
  simp [Nat.mul_comm]

/-- Increasing the minimum witness size decreases the event. -/
theorem hmsosReconstructionWitnessEvent_antitone {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Antitone (hmsosReconstructionWitnessEvent β hR x) := by
  intro s t hst φ hφ
  obtain ⟨D, hn, hc, hb, hx, ht⟩ := hφ
  exact ⟨D, hn, hc, hb, hx, hst.trans ht⟩

/-- A uniform triangle-probability bound also bounds the averaged tail.
This is the averaging step used at §6.3.1 [`sec:hmsos-reconstruction`]. -/
theorem hmsosWitnessAlpha_le_of_triangle_bound {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) (s a : ℝ)
    (h : ∀ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal ≤ a) :
    hmsosWitnessAlpha β hR ν s ≤ a := by
  have harea : 0 < (torusArea n Θ₁ Θ₂ : ℝ) := by
    unfold torusArea
    have hn := n.pos
    have h₁ := Θ₁.pos
    have h₂ := Θ₂.pos
    positivity
  unfold hmsosWitnessAlpha
  calc
    _ ≤ (2 * (torusArea n Θ₁ Θ₂ : ℝ))⁻¹ *
        ∑ _x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂), a :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
    _ = a := by
      simp only [Finset.sum_const, Finset.card_univ, hmsosReferenceTriangles_card,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — §6.3.1 [`sec:hmsos-reconstruction`]

Lean statement, verbatim:

```lean
theorem hmsosWitnessAlpha_node {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (s : ℝ) (hs : 1 ≤ s) :
    hmsosWitnessAlpha β hR ν s =
      (1 / (2 * ((n : ℝ) * ((n : ℝ) + (Θ₁ : ℝ) + (Θ₂ : ℝ))))) *
        ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
          (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal
```

* Arbitrary probability law on reference surfaces: `ν`, `IsProbabilityMeasure ν`.
* Sector and periods: `PeriodicFootprintReference n Θ₁ Θ₂`.
* `s ≥ 1`: `s`, `hs`; the definition itself exists for every real `s`.
* Source reconstruction event: `hmsosReconstructionWitnessEvent`, with every
  nonempty connected bad support, not only positive-activity supports.
* Source scale regime: `β`, `hR`; `hR` types the existing geometric
  witness construction and is automatic for sufficiently large β.
* `N₀` and normalization: the expanded denominator; `hmsosReferenceTriangles_card`
  proves that the triangle sum has exactly `2N₀` terms.
* Conclusion: the literal defining identity, with no stationarity premise.

The two event/averaging helpers are not source nodes. Their hypotheses
and conclusions are exactly their displayed signatures; the uniform
triangle bound in the averaging helper is not claimed to be proved here.
-/
