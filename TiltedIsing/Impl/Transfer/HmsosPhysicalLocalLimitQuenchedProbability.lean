-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedConnectivity

/-! # The complete-fiber displacement probability bridge

Deterministic displacement geometry is now applied
to every atom of the normalized complete marked-fiber law. Deletion
then forgets each full mark only after summing over its internal states.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) :=
  Classical.decEq _

/-- Union of complete-fiber component occurrences over any collection
of connected supports is bounded by the sum of their support activities.
The collection can include wrapped or whole-quotient supports. -/
theorem hmsosCompleteFiber_supports_occurrence_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (S : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hS : ∀ D ∈ S, PeriodicSupportConnected D) :
    (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
      {σ | ∃ D : S, σ ∈ hmsosCompleteFiberSupportEvent φ D.1} ≤
        ∑' D : S, periodicHmsosDefectActivity φ β D.1 := by
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  have he : {σ | ∃ D : S, σ ∈ hmsosCompleteFiberSupportEvent φ D.1} =
      ⋃ D : S, hmsosCompleteFiberSupportEvent φ D.1 := by
    ext σ
    simp
  rw [he]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun D =>
    hmsosCompleteFiber_support_occurrence_le φ β hβ D.1 (hS D.1 D.2))

/-- Candidate supports carrying displacement at the original physical
column. The two roots are the transverse squares immediately above and
below its horizontal reference face. -/
def hmsosDisplacementCandidateSupports {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) (r : ℕ) :
    Set (Finset (TransverseTorus n Θ₁ Θ₂)) :=
  {D | PeriodicSupportConnected D ∧ r ≤ D.card ∧
    ((QuotientAddGroup.mk (z.2,TiltedIsing.columnHeight φ.spin z) :
        TransverseTorus n Θ₁ Θ₂) ∈ D ∨
      (QuotientAddGroup.mk (z.2,TiltedIsing.columnHeight φ.spin z - 1) :
        TransverseTorus n Θ₁ Θ₂) ∈ D)}

/-- Quenched displacement probability on the complete physical HMSOS
fiber is bounded by the sum of activities of its possible carrying
supports. No event-to-gas, component-presence, or history-representation
hypothesis remains. This is the probability bridge;
the numerical good/bad witness estimate is a separate assertion. -/
theorem hmsosCompleteFiber_displacement_probability_le_support_sum
    {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (z : Square) (r : ℕ) (hr : 1 ≤ r) (hrΘ : r ≤ (Θ₁ : ℕ)) :
    (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
      {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
      ∑' D : hmsosDisplacementCandidateSupports φ z r,
        periodicHmsosDefectActivity φ β D.1 := by
  have hcover : {σ : HmsosPeriodicCompleteFiberState φ |
      r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ⊆
      {σ | ∃ D : hmsosDisplacementCandidateSupports φ z r,
        σ ∈ hmsosCompleteFiberSupportEvent φ D.1} := by
    intro σ hσ
    obtain ⟨d,hd,hcard,hroot,-⟩ :=
      hmsosCompleteFiber_displacement_carried σ z r hr hrΘ hσ
    let D : hmsosDisplacementCandidateSupports φ z r :=
      ⟨d.support,hmsosPeriodicMarkedDefect_support_connected d,hcard,hroot⟩
    exact ⟨D,⟨d,rfl⟩,hd⟩
  exact ((hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure.mono
    hcover).trans (hmsosCompleteFiber_supports_occurrence_le φ β hβ
      (hmsosDisplacementCandidateSupports φ z r) (fun D hD => hD.1))

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosCompleteFiber_supports_occurrence_le`

```lean
theorem hmsosCompleteFiber_supports_occurrence_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (S : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hS : ∀ D ∈ S, PeriodicSupportConnected D) :
    (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
      {σ | ∃ D : S, σ ∈ hmsosCompleteFiberSupportEvent φ D.1} ≤
        ∑' D : S, periodicHmsosDefectActivity φ β D.1
```

### `hmsosCompleteFiber_displacement_probability_le_support_sum`

```lean
theorem hmsosCompleteFiber_displacement_probability_le_support_sum
    {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (z : Square) (r : ℕ) (hr : 1 ≤ r) (hrΘ : r ≤ (Θ₁ : ℕ)) :
    (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
      {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
      ∑' D : hmsosDisplacementCandidateSupports φ z r,
        periodicHmsosDefectActivity φ β D.1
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
