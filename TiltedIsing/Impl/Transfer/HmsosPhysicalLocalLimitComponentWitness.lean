-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingWitnessTailStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessAverage
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedPeriodic
import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedRootGeometry
import TiltedIsing.Impl.RG.HmsosRgInputApplyFermionInput
public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassRecord

/-! # Component witnesses for HMSOS reconstruction

Theorem 5.48 [`thm:interacting-witness-tail`]. This instantiates the generic witness
tail for the actual HMSOS coefficient and six-class marked family, and
identifies the bad-component inclusion through a diagonal triangle.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Apply the prescribed-sector clause to the HMSOS marked RG family. -/
theorem hmsosInteractingWitnessTail_of_statement
    (htail : InteractingWitnessTailStatement) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (hmsosRgAdmissible K hK).betaRange, ∃ N : ℕ,
        ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori),
            T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              interactingWitnessSectorProbability
                ((hmsosRgAdmissible K hK).torusCoefficient β () T hT)
                (physicalTorusOrientationCounts n Θ₁ Θ₂)
                (hmsosRgSixClassWitnessFamily K hK β T hT) x s ≤
                  C * Real.exp (-c * max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β)) := by
  let D := hmsosRgAdmissible K hK
  obtain ⟨C, c, hC, hc, hexp, _⟩ :=
    (htail Unit D (hmsosRgMarkedWitnessBounds_sixClass K hK)).2 K hK
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hexp, hmsosRgInput_applyFermionInput K hK] with β h ⟨hβ, _⟩
  obtain ⟨N, hN⟩ := h hβ
  refine ⟨hβ, N, fun n Θ₁ Θ₂ hn hslopes T hT hscale hL x s hs => ?_⟩
  have harg : () ∈ D.parameterRange := by
    change () ∈ Set.univ
    simp
  simpa only [hmsosRgMarkedWitnessBounds_sixClass_marked] using
    hN () harg n Θ₁ Θ₂ hn hslopes T hT hscale hL x s hs

/-- Every bad component of size at least `r` meeting the given triangle
forces the reconstruction witness event at threshold `Bβ r`. The
component-size condition is imposed directly. -/
theorem hmsosReconstructionWitnessEvent_of_bad_component {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : PeriodicSupportConnected D)
    (hb : periodicFootprintBad φ (historyBudget β) D)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (r : ℕ) (hr : 1 ≤ r) (hcard : r ≤ D.card) :
    φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r) := by
  have hn : D.Nonempty := Finset.card_pos.mp ((Nat.succ_le_iff.mp hr).trans_le hcard)
  have hsub := periodicFootprintPattern_subset_enlarged φ D
    (historyBudget β) (historyLength β) (historyRadius β) hR
  rw [periodicEnlargedFootprint, if_pos hb] at hsub
  refine ⟨D, hn, hD, hb, periodicPatternSupport_mono n Θ₁ Θ₂ hsub hx, ?_⟩
  have hc : (r : ℝ) ≤ D.card := by exact_mod_cast hcard
  have hB : 0 ≤ historyBudget β := by unfold historyBudget; positivity
  have hW : ((periodicFootprintPattern φ D).card : ℝ) ≤
      (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact (mul_le_mul_of_nonneg_left hc hB).trans (hb.trans hW)

/-- The event that a complete fiber contains a component of size at
least `r` whose footprint meets a fixed diagonal triangle. -/
def hmsosTriangleComponentEvent {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :
    Set (HmsosPeriodicCompleteFiberState φ) :=
  {σ | ∃ D : Finset (TransverseTorus n Θ₁ Θ₂),
    PeriodicSupportConnected D ∧ r ≤ D.card ∧
    x ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) ∧
    σ ∈ hmsosCompleteFiberSupportEvent φ D}

/-- The rooted component tail splits into a quenched good-component
estimate and the bad reconstruction-witness event. Both apply to the
full quotient and there is no displacement threshold in this bound. -/
theorem hmsosTriangleComponentTail_quenched :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hs : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ), 1 ≤ r →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
        (hmsosTriangleComponentEvent φ x r) ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            if φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
            then 1 else 0 := by
  obtain ⟨β₀, ht⟩ := hmsosCompleteFiber_goodRooted_tail
  refine ⟨β₀, ?_⟩
  intro β hβ hR n Θ₁ Θ₂ φ hs x r hr
  let P := hmsosPeriodicCompleteFiberPMF_of_summable β φ hs
  by_cases hbad : φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
  · rw [if_pos hbad]
    have hu : P.toOuterMeasure Set.univ = 1 :=
      (P.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
    exact (P.toOuterMeasure.mono (Set.subset_univ _)).trans (hu.le.trans le_add_self)
  · rw [if_neg hbad, add_zero]
    let W := hmsosPeriodicMixedRootSquares φ x
    have hsub : hmsosTriangleComponentEvent φ x r ⊆ hmsosGoodRootedComponentEvent φ β W r := by
      rintro σ ⟨D, hD, hcard, hx, hσ⟩
      obtain ⟨v, hvD, hvW⟩ := hmsosPeriodicFootprintSupport_meets_rootSquares φ D x hx
      exact ⟨D, hD, hcard, ⟨v, hvW, hvD⟩, fun hb =>
        hbad (hmsosReconstructionWitnessEvent_of_bad_component β hR φ D hD hb x hx r hr hcard), hσ⟩
    exact (P.toOuterMeasure.mono hsub).trans
      (ht β hβ n Θ₁ Θ₂ φ hs W r (hmsosPeriodicMixedRootSquares_card_le φ x))

/-- Quenched upper bound for a large component meeting any triangle of a
finite window. The witness term is summed only over the selected window. -/
theorem hmsosWindowComponentTail_quenched :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hs : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℕ), 1 ≤ r →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
        (⋃ x ∈ A, hmsosTriangleComponentEvent φ x r) ≤
          ∑ x ∈ A, (ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            if φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
              then 1 else 0) := by
  obtain ⟨β₀, ht⟩ := hmsosTriangleComponentTail_quenched
  refine ⟨β₀, fun β hβ hR n Θ₁ Θ₂ φ hs A r hr => ?_⟩
  exact (measure_biUnion_finset_le
    (μ := (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure) A (fun x => hmsosTriangleComponentEvent φ x r)).trans
      (Finset.sum_le_sum fun x _ => ht β hβ hR n Θ₁ Θ₂ φ hs x r hr)

local instance hmsosComponentWitnessReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤

/-- The annealed window error under an arbitrary reference law followed
by the complete HMSOS fiber. The root sum uses each triangle once. -/
theorem hmsosWindowComponentTail_annealed :
    ∃ β₀ : ℝ, ∃ hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)),
        IsProbabilityMeasure ν →
      ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℕ), 1 ≤ r →
        (∫⁻ φ, (hmsosCompleteFiberPMF β (hnorm.trans hβ) φ).toOuterMeasure
          (⋃ x ∈ A, hmsosTriangleComponentEvent φ x r) ∂ν) ≤
          ∑ x ∈ A, (ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            ν (hmsosReconstructionWitnessEvent β hR x (historyBudget β * r))) := by
  obtain ⟨βg, hg⟩ := hmsosWindowComponentTail_quenched
  refine ⟨max hmsosCompleteFiberNormalizationThreshold βg, le_max_left _ _, ?_⟩
  intro β hβ hR n Θ₁ Θ₂ ν hν A r hr
  letI := hν
  let C := ENNReal.ofReal (50 * Real.exp (-β * r / 4))
  let S := fun x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) =>
    hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
  have hpoint := fun φ : PeriodicFootprintReference n Θ₁ Θ₂ =>
    hg β ((le_max_right _ _).trans hβ) hR n Θ₁ Θ₂ φ
      (hmsosCompleteFiber_weight_summable β ((le_max_left _ _).trans hβ) φ) A r hr
  refine (lintegral_mono hpoint).trans_eq ?_
  let f (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (φ : PeriodicFootprintReference n Θ₁ Θ₂) : ENNReal :=
    C + if φ ∈ S x then 1 else 0
  have hm (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : Measurable (f x) := by
    intro E _
    trivial
  change (∫⁻ φ, ∑ x ∈ A, f x φ ∂ν) = _
  rw [lintegral_finsetSum A (fun x _ => hm x)]
  apply Finset.sum_congr rfl
  intro x _
  change (∫⁻ φ, (C + if φ ∈ S x then 1 else 0) ∂ν) = C + ν (S x)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  congr 1
  exact lintegral_indicator_one (μ := ν) (s := S x) (show MeasurableSet _ from trivial)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

### `hmsosInteractingWitnessTail_of_statement`

```lean
theorem hmsosInteractingWitnessTail_of_statement
    (htail : InteractingWitnessTailStatement) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (hmsosRgAdmissible K hK).betaRange, ∃ N : ℕ,
        ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori),
            T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              interactingWitnessSectorProbability
                ((hmsosRgAdmissible K hK).torusCoefficient β  T hT)
                (physicalTorusOrientationCounts n Θ₁ Θ₂)
                (hmsosRgSixClassWitnessFamily K hK β T hT) x s ≤
                  C * Real.exp (-c * max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β))
```

Theorem 5.48 [`thm:interacting-witness-tail`]. Specializes the exact-sector branch to the HMSOS family with its six-class marked set. The slopes, temperature, periods, root and cutoff retain their order.

### `hmsosReconstructionWitnessEvent_of_bad_component`

```lean
theorem hmsosReconstructionWitnessEvent_of_bad_component {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : PeriodicSupportConnected D)
    (hb : periodicFootprintBad φ (historyBudget β) D)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (r : ℕ) (hr : 1 ≤ r) (hcard : r ≤ D.card) :
    φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
```

A connected bad support meeting the triangle forces the reference witness at the scaled component-size threshold.

### `hmsosTriangleComponentTail_quenched`

```lean
theorem hmsosTriangleComponentTail_quenched :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hs : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ), 1 ≤ r →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
        (hmsosTriangleComponentEvent φ x r) ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            if φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
            then 1 else 0
```

The finite reference, triangle and cutoff determine the whole component event. The bound has the good-component term plus the indicator of the bad witness.

### `hmsosWindowComponentTail_quenched`

```lean
theorem hmsosWindowComponentTail_quenched :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hs : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℕ), 1 ≤ r →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
        (⋃ x ∈ A, hmsosTriangleComponentEvent φ x r) ≤
          ∑ x ∈ A, (ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            if φ ∈ hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)
              then 1 else 0)
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Sum the triangle bounds over the inspected window.

### `hmsosWindowComponentTail_annealed`

```lean
theorem hmsosWindowComponentTail_annealed :
    ∃ β₀ : ℝ, ∃ hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)),
        IsProbabilityMeasure ν →
      ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℕ), 1 ≤ r →
        (∫⁻ φ, (hmsosCompleteFiberPMF β (hnorm.trans hβ) φ).toOuterMeasure
          (⋃ x ∈ A, hmsosTriangleComponentEvent φ x r) ∂ν) ≤
          ∑ x ∈ A, (ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            ν (hmsosReconstructionWitnessEvent β hR x (historyBudget β * r)))
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The reference law is arbitrary and the fiber normalization uses the displayed proved temperature threshold. The witness probabilities are under the reference law.
-/
