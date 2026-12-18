-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomPatchAgreement
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionCore

/-! # The complete finite-volume fixed-window decoder

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. A translated physical window is passed as a new
finite window. The redundant actions in
the fixed-window convergence interface are identity reindexings; physical
stationarity is a separate assertion about the compatible window family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The actual common-root physical Gibbs probability law. -/
def hmsosPhysicalCommonRootLaw (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)) :=
  ⟨hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂,hmsosPhysicalCommonRootMeasure_probability β hβ n Θ₁ Θ₂⟩

/-- Instantiate the finite-patch convergence interface on one fixed
physical window, with exact representation on all complete atoms. -/
def hmsosPhysicalFixedWindowDecoder
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe)
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) (F : Finset HexCoord)
    (hcover : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∃ j, ω ∈ hmsosCertifiedCell F j) :
    WindowDecoder HmsosCommonDiagonalData ((HexCoord → ℤ) × (HexCoord → ℤ))
      ({z : HexCoord // z ∈ F} → ℤ × ℤ)
      (fun k => conditionProbabilityMeasure
        (physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)))
        (physicalPalmCylinder HmsosCommonDecoration)) Q
      (fun k => hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)) where
  decode := hmsosCertifiedDecoder F
  decodeMeasurable := hmsosCertifiedDecoder_measurable F
  observe := hmsosPhysicalPairWindow F
  observeContinuous := hmsosPhysicalPairWindow_continuous F
  finiteVolumeDecode := fun k => hmsosEveryAtomDecoder (observe (n k) (Θ₁ k) (Θ₂ k)) F
  finiteVolumeDecodeMeasurable := fun k => hmsosEveryAtomDecoder_measurable _ F
  finiteVolumeRepresentation := by
    intro k
    apply Subtype.ext
    exact hmsosEveryAtomDecoder_finiteVolumeRepresentation observe ho β hβ _ _ _ F
  patchCylinder := hmsosCertifiedCell F
  patchCylinderClopen := hmsosCertifiedCell_isClopen F
  patchValue := hmsosCertifiedValue F
  decodeOnPatch := hmsosCertifiedDecoder_on_cell F
  patchCover := hcover
  patchThreshold := fun j => (Filter.eventually_atTop.mp
    (hmsosEveryAtomDecoder_patchAgreement observe ho F n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw j)).choose
  patchAgreement := fun j => (Filter.eventually_atTop.mp
    (hmsosEveryAtomDecoder_patchAgreement observe ho F n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw j)).choose_spec
  diagonalTranslate := fun _ => id
  physicalReroot := fun _ => id
  physicalRerootContinuous := fun _ => continuous_id
  translationCovariant := fun _ _ => rfl

/-- The actual complete common-root laws converge on every finite
physical window to the certified decoder of the conditioned joint law.
There is no finite-volume decoder or patch-agreement premise. -/
theorem hmsosPhysicalLocalLimit_windowConvergence
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe)
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration))
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
        (physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)))
        (physicalPalmCylinder HmsosCommonDecoration)) atTop
      (𝓝 (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration))))
    (F : Finset HexCoord) :
    Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
      (hmsosPhysicalPairWindow F)) atTop
      (𝓝 ((conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)).map
        (hmsosCertifiedDecoder F))) := by
  have hc := hmsosConditionProbabilityMeasure_ae Q _ hpos
    (hmsosCertifiedCell_cover_ae M₀ Q hvalid L hmarg)
  have hcover : ∀ᵐ ω ∂(conditionProbabilityMeasure Q
      (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData),
      ∃ j, ω ∈ hmsosCertifiedCell F j := by
    filter_upwards [hc] with ω hω
    exact hω F
  exact physical_reconstruction_finite_patch_limit_of_conditioned_local_convergence _ _ _
    (hmsosPhysicalFixedWindowDecoder observe ho β hβ n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw
      (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)) F hcover) hlocal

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

### `hmsosPhysicalLocalLimit_windowConvergence`

```lean
theorem hmsosPhysicalLocalLimit_windowConvergence
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe)
 (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
 (hw: HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration))
 (hlocal: Tendsto (fun k => conditionProbabilityMeasure
 (physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)))
 (physicalPalmCylinder HmsosCommonDecoration)) atTop
 (𝓝 (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration))))
 (F: Finset HexCoord):
 Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
 (hmsosPhysicalPairWindow F)) atTop
 (𝓝 ((conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)).map
 (hmsosCertifiedDecoder F)))
```

-/
