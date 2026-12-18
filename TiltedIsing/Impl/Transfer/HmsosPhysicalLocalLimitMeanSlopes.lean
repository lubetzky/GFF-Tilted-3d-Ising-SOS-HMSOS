-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanes

/-! # Equality of the physical and reference mean slopes

Eq. (6.25) [`eq:physical-limit-slopes`]. Common rerooting cancels in the integrable
displacement; stationarity makes its increment have zero expectation.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The integrable displacement changes neither physical mean gradient. -/
theorem hmsosPhysicalCoupling_mean_slopes
    (L : StationaryErgodicLozengeLaw)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hPalm : (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (hstat : ∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
      (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
    (β C c c' : ℝ) (Cp : ℝ → ℝ)
    (hb : HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp)
    (i : Fin 2) :
    Integrable (fun p => ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
    Integrable (fun p => ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
    (∫ p, ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) =
      -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 ∧
    (∫ p, ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) =
      -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 := by
  let r : ((HexCoord → ℤ) × (HexCoord → ℤ)) → ℝ :=
    fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ)
  have hr : Measurable r := by unfold r hmsosTransferDisplacement; fun_prop
  have hν : Integrable (fun x : ℤ => (x : ℝ))
      (hmsosPhysicalCouplingDisplacementLaw μ : Measure ℤ) := by
    apply (integrable_norm_iff ((measurable_of_countable _).aestronglyMeasurable)).mp
    simpa only [Real.rpow_one,Real.norm_eq_abs] using (hb.2 1 (by norm_num)).1
  have hr0 : Integrable r (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) :=
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hmsosPhysicalPairDisplacement_continuous.measurable.aemeasurable).mp hν
  let s := physicalSlopeBaseStep i
  have he (p : (HexCoord → ℤ) × (HexCoord → ℤ)) :
      r (hmsosPhysicalPairShift s p) = ((hmsosTransferDisplacement p s : ℤ) : ℝ) := by
    simp only [r,hmsosTransferDisplacement_shift,hmsosDisplacementShift,zero_add]
  have hrs : Integrable (fun p => ((hmsosTransferDisplacement p s : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) := by
    have hh := memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hr0).comp_measurePreserving (hstat s))
    simpa only [Function.comp_def,he] using hh
  have hmean : (∫ p, ((hmsosTransferDisplacement p s : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) =
      ∫ p,r p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) := by
    have hh := integral_map (μ := (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
      (hstat s).measurable.aemeasurable hr.aestronglyMeasurable
    rw [(hstat s).map_eq] at hh
    calc
      _ = ∫ p,r (hmsosPhysicalPairShift s p) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun p => (he p).symm))
      _ = _ := hh.symm
  have hgrad := hmsosPalmReference_mean_slopes L i
  rw [← hPalm] at hgrad
  have hf : Measurable (fun φ : HexCoord → ℤ => ((φ s-φ 0 : ℤ) : ℝ)) := by fun_prop
  have hφ : Integrable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
      ((p.1 s-p.1 0 : ℤ) : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hgrad.1
  have hφmean : (∫ p, ((p.1 s-p.1 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) =
      -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 := by
    rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable] at hgrad
    exact hgrad.2
  have hid : (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => ((p.2 s-p.2 0 : ℤ) : ℝ)) =
      fun p => ((p.1 s-p.1 0 : ℤ) : ℝ)+(((hmsosTransferDisplacement p s : ℤ) : ℝ)-r p) := by
    funext p
    simp only [r,hmsosTransferDisplacement,Int.cast_sub]
    ring
  refine ⟨hφ,?_,hφmean,?_⟩
  · rw [hid]
    exact hφ.add (hrs.sub hr0)
  · change (∫ p, ((p.2 s-p.2 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) = _
    rw [hid]
    calc
      _ = (∫ p, ((p.1 s-p.1 0 : ℤ) : ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) +
          ∫ p, (((hmsosTransferDisplacement p s : ℤ) : ℝ)-r p) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) :=
        integral_add hφ (hrs.sub hr0)
      _ = _ := by rw [integral_sub hrs hr0,hmean,hφmean]; ring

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

### `hmsosPhysicalCoupling_mean_slopes`

```lean
theorem hmsosPhysicalCoupling_mean_slopes
 (L: StationaryErgodicLozengeLaw)
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hPalm: (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
 (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
 (hstat: ∀ v: HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
 (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
 (β C c c' : ℝ) (Cp: ℝ → ℝ)
 (hb: HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp)
 (i: Fin 2):
 Integrable (fun p => ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ): ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
 Integrable (fun p => ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ): ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) ∧
 (∫ p, ((p.1 (physicalSlopeBaseStep i)-p.1 0 : ℤ): ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) =
 -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 ∧
 (∫ p, ((p.2 (physicalSlopeBaseStep i)-p.2 0 : ℤ): ℝ) ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) =
 -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2
```

-/
