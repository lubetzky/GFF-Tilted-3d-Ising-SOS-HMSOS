-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlaneMeasurable

/-! # The common physical limiting plane

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The reference plane is transferred through the
actual Palm marginal; the decoded height differs by the proved
logarithmic displacement.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The source's fixed shift of physical squares preserves the limiting plane. -/
theorem hmsosUniformPhysicalPlaneField_shift (a b : ℝ) (h : HexCoord → ℤ)
    (hh : HmsosUniformPhysicalPlaneField a b h) :
    HmsosUniformPhysicalPlaneField a b (fun z => h (z+(1,1))-1) := by
  intro ε hε
  obtain ⟨R₀,hR₀,hbound⟩ := hh (ε/4) (by positivity)
  refine ⟨max R₀ (max 1 (2*|1+a+b|/ε)),le_trans hR₀ (le_max_left _ _),?_⟩
  intro R hR z hz
  have hRR : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hcR : 2*|1+a+b|/ε ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hz' : physicalBaseRadius (z+(1,1)) ≤ R+1 := by
    have hz₁ : |(z.1 : ℝ)| ≤ R := (le_max_left _ _).trans hz
    have hz₂ : |(z.2 : ℝ)| ≤ R := (le_max_right _ _).trans hz
    apply max_le
    · change |((z.1+1 : ℤ) : ℝ)| ≤ R+1
      simp only [Int.cast_add,Int.cast_one]
      exact (abs_add_le _ _).trans (by simpa using add_le_add_right hz₁ 1)
    · change |((z.2+1 : ℤ) : ℝ)| ≤ R+1
      simp only [Int.cast_add,Int.cast_one]
      exact (abs_add_le _ _).trans (by simpa using add_le_add_right hz₂ 1)
  have hh' := hbound (R+1) (by linarith) (z+(1,1)) hz'
  have hid : ((h (z+(1,1))-1 : ℤ) : ℝ)+a*(z.1 : ℝ)+b*(z.2 : ℝ) =
      ((h (z+(1,1)) : ℝ)+a*((z+(1,1)).1 : ℝ)+b*((z+(1,1)).2 : ℝ))-(1+a+b) := by
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_sub,Int.cast_add,Int.cast_one]
    ring
  rw [hid]
  have hab := abs_add_le ((h (z+(1,1)) : ℝ)+a*((z+(1,1)).1 : ℝ)+b*((z+(1,1)).2 : ℝ)) (-(1+a+b))
  simp only [abs_neg,← sub_eq_add_neg] at hab
  have hc := (div_le_iff₀ hε).mp hcR
  nlinarith

/-- The actual Palm reference law has the physical reference plane. -/
theorem hmsosPalmReference_plane (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ φ ∂((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight),
      HmsosUniformPhysicalPlaneField
        (lozengeOrientationDensity L 0/lozengeOrientationDensity L 2)
        (lozengeOrientationDensity L 1/lozengeOrientationDensity L 2) φ := by
  apply (ae_map_iff hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable
    (hmsosUniformPhysicalPlaneField_measurable _ _)).mpr
  have hp := positive_density_proper_lift_fibers_height_unconditional L
  have hh : ∀ᵐ M ∂L.measure,HmsosUniformPhysicalPlaneField
      (lozengeOrientationDensity L 0/lozengeOrientationDensity L 2)
      (lozengeOrientationDensity L 1/lozengeOrientationDensity L 2) (physicalPalmReferenceHeight M) := by
    filter_upwards [hp] with M hM
    apply hmsosUniformPhysicalPlaneField_shift
    exact hM.2.2.2.2
  unfold hmsosTransferPalmMeasure
  apply Measure.ae_smul_measure
  exact ae_restrict_of_ae hh

/-- Reference planes are properties of the actual reconstructed pair law. -/
theorem hmsosPhysicalCoupling_reference_plane
    (L : StationaryErgodicLozengeLaw)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hPalm : (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight) :
    HasUniformPhysicalPlane (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (fun z p => (p.1 z : ℝ))
      (lozengeOrientationDensity L 0/lozengeOrientationDensity L 2)
      (lozengeOrientationDensity L 1/lozengeOrientationDensity L 2) := by
  have hh := hmsosPalmReference_plane L
  rw [← hPalm] at hh
  exact ae_of_ae_map measurable_fst.aemeasurable hh

/-- The source additive logarithmic estimate implies the form used by
its plane-transfer lemma. -/
theorem hmsosPhysicalCoupling_logarithmic_form
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (K : ℝ) (hK : 0 ≤ K)
    (hlog : ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),∃ B : ℕ,∀ z : HexCoord,
      |((hmsosTransferDisplacement p z : ℤ) : ℝ)| ≤ B+K*Real.log (2+physicalBaseRadius z)) :
    HasLogarithmicPhysicalDisplacement (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (fun p z => ((hmsosTransferDisplacement p z : ℤ) : ℝ)) := by
  filter_upwards [hlog] with p hp
  obtain ⟨B,hB⟩ := hp
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K+B/Real.log 2,by positivity,?_⟩
  intro z
  have hrad : 0 ≤ physicalBaseRadius z := by unfold physicalBaseRadius; positivity
  have hl : Real.log 2 ≤ Real.log (2+physicalBaseRadius z) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hb : (B : ℝ) ≤ (B/Real.log 2)*Real.log (2+physicalBaseRadius z) := by
    calc
      (B : ℝ) = (B/Real.log 2)*Real.log 2 := (div_mul_cancel₀ _ htwo.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hh := hB z
  nlinarith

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

### `hmsosUniformPhysicalPlaneField_shift`

```lean
theorem hmsosUniformPhysicalPlaneField_shift (a b: ℝ) (h: HexCoord → ℤ)
 (hh: HmsosUniformPhysicalPlaneField a b h):
 HmsosUniformPhysicalPlaneField a b (fun z => h (z+(1,1))-1)
```

### `hmsosPalmReference_plane`

```lean
theorem hmsosPalmReference_plane (L: StationaryErgodicLozengeLaw):
 ∀ᵐ φ ∂((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight),
 HmsosUniformPhysicalPlaneField
 (lozengeOrientationDensity L 0/lozengeOrientationDensity L 2)
 (lozengeOrientationDensity L 1/lozengeOrientationDensity L 2) φ
```

### `hmsosPhysicalCoupling_reference_plane`

```lean
theorem hmsosPhysicalCoupling_reference_plane
 (L: StationaryErgodicLozengeLaw)
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hPalm: (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
 (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight):
 HasUniformPhysicalPlane (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (fun z p => (p.1 z: ℝ))
 (lozengeOrientationDensity L 0/lozengeOrientationDensity L 2)
 (lozengeOrientationDensity L 1/lozengeOrientationDensity L 2)
```

### `hmsosPhysicalCoupling_logarithmic_form`

```lean
theorem hmsosPhysicalCoupling_logarithmic_form
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (K: ℝ) (hK: 0 ≤ K)
 (hlog: ∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),∃ B: ℕ,∀ z: HexCoord,
 |((hmsosTransferDisplacement p z: ℤ): ℝ)| ≤ B+K*Real.log (2+physicalBaseRadius z)):
 HasLogarithmicPhysicalDisplacement (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (fun p z => ((hmsosTransferDisplacement p z: ℤ): ℝ))
```

-/
