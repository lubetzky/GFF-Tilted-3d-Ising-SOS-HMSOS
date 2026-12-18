-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitApplication

/-! # Stationary ergodic displacement of the constructed physical coupling

§6.1 [`sec:quantitative-coordinate-change`]. Displacement is a factor of the
whole common-root coupling, retaining all reference correlations.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Borel displacement on the whole pair carrier. -/
theorem hmsosTransferDisplacement_measurable : Measurable hmsosTransferDisplacement := by
  unfold hmsosTransferDisplacement
  fun_prop

/-- Common rerooting cancels from displacement at every physical site. -/
theorem hmsosTransferDisplacement_shift (v : HexCoord) (p : (HexCoord → ℤ) × (HexCoord → ℤ)) :
    hmsosTransferDisplacement (hmsosPhysicalPairShift v p) =
      hmsosDisplacementShift v (hmsosTransferDisplacement p) := by
  funext z
  simp only [hmsosTransferDisplacement,hmsosPhysicalPairShift,hmsosDisplacementShift]
  ring

/-- The exact displacement law inherits physical stationarity and ergodicity. -/
theorem hmsosPhysicalCoupling_stationaryErgodicDisplacement
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hstat : ∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure _) (μ : Measure _))
    (herg : ∀ E : Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
      (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) →
        (μ : Measure _) E = 0 ∨ (μ : Measure _) Eᶜ = 0) :
    HmsosStationaryErgodicDisplacement ((μ : Measure _).map hmsosTransferDisplacement) := by
  constructor
  · intro v
    have hs : Measurable (hmsosDisplacementShift v) := by
      unfold hmsosDisplacementShift
      fun_prop
    refine ⟨hs,?_⟩
    rw [Measure.map_map hs hmsosTransferDisplacement_measurable]
    have hh := congrArg (fun m : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)) =>
      m.map hmsosTransferDisplacement) (hstat v).map_eq
    rw [Measure.map_map hmsosTransferDisplacement_measurable (hstat v).measurable] at hh
    rw [show hmsosDisplacementShift v ∘ hmsosTransferDisplacement =
      hmsosTransferDisplacement ∘ hmsosPhysicalPairShift v from
        funext (fun p => (hmsosTransferDisplacement_shift v p).symm)]
    exact hh
  · intro E hE hInv
    have hp : ∀ v,hmsosPhysicalPairShift v ⁻¹' (hmsosTransferDisplacement ⁻¹' E) =
        hmsosTransferDisplacement ⁻¹' E := by
      intro v
      ext p
      change hmsosTransferDisplacement (hmsosPhysicalPairShift v p) ∈ E ↔ _
      rw [hmsosTransferDisplacement_shift]
      exact Set.ext_iff.mp (hInv v) _
    have hh := herg _ (hmsosTransferDisplacement_measurable hE) hp
    simpa only [Measure.map_apply hmsosTransferDisplacement_measurable hE,
      Measure.map_apply hmsosTransferDisplacement_measurable hE.compl,Set.preimage_compl] using hh

/-- The physical square moment comes from the actual displacement law. -/
theorem hmsosPhysicalCoupling_square_integrable
    (β : ℝ) (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (C c c' : ℝ) (Cp : ℝ → ℝ)
    (hb : HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp) :
    Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ)^2) (μ : Measure _) := by
  have hi := hmsosPhysicalLocalLimit_integrable_sq_of_limitingBounds hb
  have hf : Measurable (fun z : ℤ => (z : ℝ)^2) := measurable_of_countable _
  exact (integrable_map_measure hf.aestronglyMeasurable
    hmsosPhysicalPairDisplacement_continuous.measurable.aemeasurable).mp hi

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosTransferDisplacement_measurable`

```lean
theorem hmsosTransferDisplacement_measurable: Measurable hmsosTransferDisplacement
```

### `hmsosTransferDisplacement_shift`

```lean
theorem hmsosTransferDisplacement_shift (v: HexCoord) (p: (HexCoord → ℤ) × (HexCoord → ℤ)):
 hmsosTransferDisplacement (hmsosPhysicalPairShift v p) =
 hmsosDisplacementShift v (hmsosTransferDisplacement p)
```

### `hmsosPhysicalCoupling_stationaryErgodicDisplacement`

```lean
theorem hmsosPhysicalCoupling_stationaryErgodicDisplacement
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hstat: ∀ v: HexCoord,MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure _) (μ : Measure _))
 (herg: ∀ E: Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
 (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) →
 (μ : Measure _) E = 0 ∨ (μ : Measure _) Eᶜ = 0):
 HmsosStationaryErgodicDisplacement ((μ : Measure _).map hmsosTransferDisplacement)
```

### `hmsosPhysicalCoupling_square_integrable`

```lean
theorem hmsosPhysicalCoupling_square_integrable
 (β : ℝ) (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (C c c' : ℝ) (Cp: ℝ → ℝ)
 (hb: HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp):
 Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ): ℝ)^2) (μ : Measure _)
```

-/
