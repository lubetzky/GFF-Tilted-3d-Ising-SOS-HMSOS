-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedDisplacementBound

/-! # Fixed-site form of the annealed displacement bound

Stationarity is expressed on the
actual joint law of the two heights with one common physical root.
It is not stationarity of separately rooted reference and physical fields.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section
local instance hmsosAnnealedStationarityReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤

/-- Two height functions in their common physical root. -/
abbrev HmsosPhysicalHeightPair := (Square → ℤ) × (Square → ℤ)

/-- Translate the two fields and subtract the same physical height from
both. This is the physical translation action on a common-root pair. -/
def hmsosPhysicalHeightPairShift (z : Square) (p : HmsosPhysicalHeightPair) :
    HmsosPhysicalHeightPair :=
  (fun x => p.1 (x+z) - p.1 z, fun x => p.2 (x+z) - p.1 z)

/-- Decode both heights from every complete-fiber atom and subtract the
same physical height at the origin. -/
def hmsosCompleteFiberHeightPair {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) : HmsosPhysicalHeightPair :=
  let H := fun x => TiltedIsing.columnHeight (physicalHmsosQuotientSpin σ.1) x
  (fun x => H x-H 0, fun x => TiltedIsing.columnHeight φ.spin x-H 0)

/-- The actual joint probability of a common-root pair event, after
sampling the reference and then its full normalized physical fiber. -/
def hmsosAnnealedHeightPairMass {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (E : Set HmsosPhysicalHeightPair) : ENNReal :=
  ∫⁻ φ, (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
    {σ | hmsosCompleteFiberHeightPair σ ∈ E} ∂ν

/-- Translation invariance of the actual jointly sampled, commonly
rooted pair law, quantified over all events of the two height fields. -/
def HmsosAnnealedJointTranslationInvariant {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) : Prop :=
  ∀ (z : Square) (E : Set HmsosPhysicalHeightPair),
    hmsosAnnealedHeightPairMass β hβ ν ((hmsosPhysicalHeightPairShift z) ⁻¹' E) =
      hmsosAnnealedHeightPairMass β hβ ν E

/-- Displacement probability at a fixed original physical base square. -/
def hmsosAnnealedDisplacementAt {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) (z : Square) (r : ℕ) : ENNReal :=
  ∫⁻ φ, (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
    {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ∂ν

/-- Common rooting cancels exactly in the displacement event. -/
theorem hmsosAnnealedDisplacementAt_eq_pairMass {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) (z : Square) (r : ℕ) :
    hmsosAnnealedDisplacementAt β hβ ν z r =
      hmsosAnnealedHeightPairMass β hβ ν {p | r ≤ (p.1 z-p.2 z).natAbs} := by
  unfold hmsosAnnealedDisplacementAt hmsosAnnealedHeightPairMass
  apply lintegral_congr
  intro φ
  congr 1
  ext σ
  simp only [Set.mem_setOf_eq, hmsosCompleteFiberHeightPair,
    hmsosCompleteFiberDisplacement, sub_sub_sub_cancel_right]

/-- Joint physical stationarity makes every fixed-site displacement law
identical to its origin law. -/
theorem hmsosAnnealedDisplacementAt_stationary {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (hstat : HmsosAnnealedJointTranslationInvariant β hβ ν) (z : Square) (r : ℕ) :
    hmsosAnnealedDisplacementAt β hβ ν z r = hmsosAnnealedDisplacementAt β hβ ν 0 r := by
  rw [hmsosAnnealedDisplacementAt_eq_pairMass, hmsosAnnealedDisplacementAt_eq_pairMass]
  have he : (hmsosPhysicalHeightPairShift z) ⁻¹'
      {p : HmsosPhysicalHeightPair | r ≤ (p.1 0-p.2 0).natAbs} =
      {p | r ≤ (p.1 z-p.2 z).natAbs} := by
    ext p
    simp [hmsosPhysicalHeightPairShift,sub_sub_sub_cancel_right]
  rw [← he]
  exact hstat z _

/-- A stationary joint law has the same displacement probability at an
independent uniform physical square and at every specified square. -/
theorem hmsosAnnealedDisplacementMass_eq_fixedSite {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (hstat : HmsosAnnealedJointTranslationInvariant β hβ ν) (z : Square) (r : ℕ) :
    hmsosAnnealedDisplacementMass β hβ ν r = hmsosAnnealedDisplacementAt β hβ ν z r := by
  have hm (f : PeriodicFootprintReference n Θ₁ Θ₂ → ENNReal) : Measurable f := by
    intro s hs
    trivial
  unfold hmsosAnnealedDisplacementMass
  rw [lintegral_finsetSum _ (fun _ _ => hm _)]
  change ((n : ℕ)^2 : ENNReal)⁻¹ *
    (∑ y : HmsosPhysicalBaseSquares n,
      hmsosAnnealedDisplacementAt β hβ ν (hmsosPhysicalBaseSquare y) r) = _
  have hall (y : HmsosPhysicalBaseSquares n) :
      hmsosAnnealedDisplacementAt β hβ ν (hmsosPhysicalBaseSquare y) r =
      hmsosAnnealedDisplacementAt β hβ ν z r :=
    (hmsosAnnealedDisplacementAt_stationary β hβ ν hstat _ r).trans
      (hmsosAnnealedDisplacementAt_stationary β hβ ν hstat z r).symm
  simp_rw [hall]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have ha0 : ((n : ℕ)^2 : ENNReal) ≠ 0 := by exact_mod_cast pow_ne_zero 2 n.ne_zero
  have hat : ((n : ℕ)^2 : ENNReal) ≠ ⊤ := by finiteness
  rw [← pow_two, ← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- Fixed-site specialization of the same annealed bound under exactly
the source's translation invariance condition on the jointly sampled law. -/
theorem hmsosAnnealedDisplacementWitness_fixedSite :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)), IsProbabilityMeasure ν →
          HmsosAnnealedJointTranslationInvariant β (hβ₀.trans hβ) ν →
          ∀ (z : Square) (r : ℕ), 1 ≤ r → r ≤ (Θ₁ : ℕ) →
          (hmsosAnnealedDisplacementAt β (hβ₀.trans hβ) ν z r).toReal ≤
            50 * Real.exp (-β*r/4) +
              (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
                hmsosWitnessAlpha β hR ν (historyBudget β*r) := by
  obtain ⟨β₀,hβ₀,hbound⟩ := hmsosAnnealedDisplacementWitness_uniform
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ
  obtain ⟨hR,hb⟩ := hbound β hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ν hν hstat z r hr hrΘ
  rw [← hmsosAnnealedDisplacementMass_eq_fixedSite β (hβ₀.trans hβ) ν hstat z r]
  exact hb n Θ₁ Θ₂ ν hν r hr hrΘ

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosAnnealedDisplacementAt_eq_pairMass`

```lean
theorem hmsosAnnealedDisplacementAt_eq_pairMass {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) (z : Square) (r : ℕ) :
    hmsosAnnealedDisplacementAt β hβ ν z r =
      hmsosAnnealedHeightPairMass β hβ ν {p | r ≤ (p.1 z-p.2 z).natAbs}
```

### `hmsosAnnealedDisplacementAt_stationary`

```lean
theorem hmsosAnnealedDisplacementAt_stationary {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (hstat : HmsosAnnealedJointTranslationInvariant β hβ ν) (z : Square) (r : ℕ) :
    hmsosAnnealedDisplacementAt β hβ ν z r = hmsosAnnealedDisplacementAt β hβ ν 0 r
```

### `hmsosAnnealedDisplacementMass_eq_fixedSite`

```lean
theorem hmsosAnnealedDisplacementMass_eq_fixedSite {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (hstat : HmsosAnnealedJointTranslationInvariant β hβ ν) (z : Square) (r : ℕ) :
    hmsosAnnealedDisplacementMass β hβ ν r = hmsosAnnealedDisplacementAt β hβ ν z r
```

### `hmsosAnnealedDisplacementWitness_fixedSite`

```lean
theorem hmsosAnnealedDisplacementWitness_fixedSite :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)), IsProbabilityMeasure ν →
          HmsosAnnealedJointTranslationInvariant β (hβ₀.trans hβ) ν →
          ∀ (z : Square) (r : ℕ), 1 ≤ r → r ≤ (Θ₁ : ℕ) →
          (hmsosAnnealedDisplacementAt β (hβ₀.trans hβ) ν z r).toReal ≤
            50 * Real.exp (-β*r/4) +
              (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
                hmsosWitnessAlpha β hR ν (historyBudget β*r)
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
