-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmReferenceLaw

/-! # Physical reference slopes under the actual Palm law

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; eq. (6.25) [`eq:physical-limit-slopes`]. The mass-transport integral is
normalized by the same horizontal-face event as the reconstructed law.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The source Palm measure is normalized restriction to the proper graph section. -/
theorem hmsosTransferPalmMeasure_eq_section (L : StationaryErgodicLozengeLaw) :
    hmsosTransferPalmMeasure L = (L.measure physicalPalmSection)⁻¹ •
      L.measure.restrict physicalPalmSection := by
  have ha := physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds
  rw [hmsosTransferPalmMeasure,← measure_congr ha,← Measure.restrict_congr_set ha]
  rfl

/-- The physical slope observable is the source's transport increment on the Palm section. -/
theorem hmsosPalmReference_increment_ae (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    (fun M => ((physicalPalmReferenceHeight M (physicalSlopeBaseStep i)-
      physicalPalmReferenceHeight M 0 : ℤ) : ℝ)) =ᵐ[hmsosTransferPalmMeasure L]
        (fun M => physicalPalmSlopeIncrement M i) := by
  rw [hmsosTransferPalmMeasure_eq_section]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem physicalPalmSection_measurable] with M hM
  have hg := hM.1
  change ((TiltedIsing.columnHeight (matchingSurface M) (physicalSlopeBaseStep i+(1,1))-1-
    (TiltedIsing.columnHeight (matchingSurface M) ((0:HexCoord)+(1,1))-1) : ℤ) : ℝ) = _
  simp only [zero_add,sub_sub_sub_cancel_right]
  rw [physicalPalmSlopeIncrement,physicalSlopeGraphExtendedColumnHeight,
    physicalSlopeGraphExtendedColumnHeight,if_pos hg,if_pos hg,add_comm (physicalSlopeBaseStep i)]

/-- The normalized physical reference marginal has exactly the source mean slope. -/
theorem hmsosPalmReference_mean_slopes (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    Integrable (fun φ : HexCoord → ℤ => ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ) : ℝ))
      ((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight) ∧
    (∫ φ : HexCoord → ℤ, ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ) : ℝ)
      ∂((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)) =
        -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 := by
  have hi := (physical_reconstruction_transport_slopes L boundedBirkhoffInput_holds i).1
  have hm : Measurable (fun φ : HexCoord → ℤ => ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ) : ℝ)) := by
    fun_prop
  have he := hmsosPalmReference_increment_ae L i
  have hin : Integrable (fun M => physicalPalmSlopeIncrement M i) (hmsosTransferPalmMeasure L) := by
    rw [hmsosTransferPalmMeasure_eq_section]
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.toReal_pos_iff.mp (physicalPalmSection_measure_pos L boundedBirkhoffInput_holds)).1))
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable
      hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable).mpr
    exact hin.congr he.symm
  · rw [integral_map hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable hm.aestronglyMeasurable]
    rw [integral_congr_ae he,hmsosTransferPalmMeasure_eq_section,integral_smul_measure]
    have hs := (physical_reconstruction_transport_slopes L boundedBirkhoffInput_holds i).2
    change _ = -(lozengeOrientationDensity L (physicalSlopeNormal i)/lozengeOrientationDensity L 2) at hs
    have heq : physicalSlopeNormal i = i.castSucc := rfl
    rw [heq] at hs
    have hs' : physicalPalmExpectedSlope L i =
        -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2 := by
      simpa only [neg_div] using hs
    rw [← hs',physicalPalmExpectedSlope]
    simp only [ENNReal.toReal_inv,Measure.real,smul_eq_mul]
    ring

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

### `hmsosTransferPalmMeasure_eq_section`

```lean
theorem hmsosTransferPalmMeasure_eq_section (L: StationaryErgodicLozengeLaw):
 hmsosTransferPalmMeasure L = (L.measure physicalPalmSection)⁻¹ •
 L.measure.restrict physicalPalmSection
```

### `hmsosPalmReference_increment_ae`

```lean
theorem hmsosPalmReference_increment_ae (L: StationaryErgodicLozengeLaw) (i: Fin 2):
 (fun M => ((physicalPalmReferenceHeight M (physicalSlopeBaseStep i)-
 physicalPalmReferenceHeight M 0 : ℤ): ℝ)) =ᵐ[hmsosTransferPalmMeasure L]
 (fun M => physicalPalmSlopeIncrement M i)
```

### `hmsosPalmReference_mean_slopes`

```lean
theorem hmsosPalmReference_mean_slopes (L: StationaryErgodicLozengeLaw) (i: Fin 2):
 Integrable (fun φ : HexCoord → ℤ => ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ): ℝ))
 ((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight) ∧
 (∫ φ : HexCoord → ℤ, ((φ (physicalSlopeBaseStep i)-φ 0 : ℤ): ℝ)
 ∂((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)) =
 -lozengeOrientationDensity L i.castSucc/lozengeOrientationDensity L 2
```

-/
