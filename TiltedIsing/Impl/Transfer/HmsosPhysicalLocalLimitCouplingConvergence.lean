-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowDecoder
public import TiltedIsing.Impl.Transfer.PhysicalPalmLimit

/-! # Identification of the compatible decoded physical local limit

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Every finite physical window of the complete Gibbs
law converges to the same decoded common-root coupling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The window laws of the single decoded coupling are the certified
window decoders of the conditioned raw joint law. -/
theorem hmsosDecodedPhysicalCoupling_window
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) (F : Finset HexCoord) :
    (hmsosDecodedPhysicalCoupling Q).map (hmsosPhysicalPairWindow F) =
      (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)).map
        (hmsosCertifiedDecoder F) := by
  apply Subtype.ext
  change ((conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) :
    Measure HmsosCommonDiagonalData).map hmsosDecodedCommonPair).map _ = _
  rw [Measure.map_map (hmsosPhysicalPairWindow_continuous F).measurable
    hmsosDecodedCommonPair_measurable]
  apply Measure.map_congr
  filter_upwards [hmsosDecodedCommonPair_realized_ae M₀ Q hvalid L hmarg hpos] with ω hω
  obtain ⟨M,he,σ,hM,hD,hpair,hwin,hsort⟩ := hω
  exact (hwin F).symm

/-- Actual finite-volume common-root windows converge to one compatible
physical coupling; no atom, branch or displacement is omitted. -/
theorem hmsosPhysicalLocalLimit_couplingWindowConvergence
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
      (𝓝 ((hmsosDecodedPhysicalCoupling Q).map (hmsosPhysicalPairWindow F))) := by
  rw [hmsosDecodedPhysicalCoupling_window M₀ Q hvalid L hmarg hpos F]
  exact hmsosPhysicalLocalLimit_windowConvergence observe ho β hβ n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw
    M₀ Q hvalid L hmarg hpos hlocal F

/-- The origin displacement is a continuous finite-window observation. -/
def hmsosOriginWindowDisplacement (w : {z : HexCoord // z ∈ ({0} : Finset HexCoord)} → ℤ × ℤ) : ℤ :=
  (w ⟨0,by simp⟩).2 - (w ⟨0,by simp⟩).1

theorem hmsosOriginWindowDisplacement_continuous : Continuous hmsosOriginWindowDisplacement := by
  unfold hmsosOriginWindowDisplacement
  fun_prop

/-- Full common-root Gibbs displacement is exactly the original
physical-root displacement law in the limiting-moments statement. -/
theorem hmsosPhysicalCommonRootMeasure_displacement (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map (fun p => p.2 0-p.1 0) =
      hmsosPhysicalRootDisplacementMeasure β n Θ₁ Θ₂ := by
  have hm : Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => p.2 0-p.1 0) := by
    exact ((measurable_pi_apply 0).comp measurable_snd).sub
      ((measurable_pi_apply 0).comp measurable_fst)
  have hh (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
      (hmsosPhysicalCommonRootPair H).2 0 - (hmsosPhysicalCommonRootPair H).1 0 =
        hmsosPhysicalRootDisplacement H := by
    have hz := (physicalPalmCommonRoot H).property
    change rootingT1Height (physicalPalmCommonRoot H).val.val 0 = 0 at hz
    simp only [hmsosPhysicalCommonRootPair,Prod.fst,Prod.snd,hz,sub_zero]
    change physicalHmsosTranslate (0,0,-rootingT1Height H.val 0) H.val 0 = _
    simp [physicalHmsosTranslate,hmsosPhysicalRootDisplacement,sub_eq_add_neg]
    rfl
  simp only [hmsosPhysicalCommonRootMeasure,hmsosPhysicalRootDisplacementMeasure,
    Measure.map_smul _ hm.aemeasurable,Measure.map_sum hm.aemeasurable,Measure.map_dirac' hm,hh]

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

### `hmsosDecodedPhysicalCoupling_window`

```lean
theorem hmsosDecodedPhysicalCoupling_window
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) (F: Finset HexCoord):
 (hmsosDecodedPhysicalCoupling Q).map (hmsosPhysicalPairWindow F) =
 (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)).map
 (hmsosCertifiedDecoder F)
```

### `hmsosPhysicalLocalLimit_couplingWindowConvergence`

```lean
theorem hmsosPhysicalLocalLimit_couplingWindowConvergence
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
 (𝓝 ((hmsosDecodedPhysicalCoupling Q).map (hmsosPhysicalPairWindow F)))
```

### `hmsosOriginWindowDisplacement_continuous`

```lean
theorem hmsosOriginWindowDisplacement_continuous: Continuous hmsosOriginWindowDisplacement
```

### `hmsosPhysicalCommonRootMeasure_displacement`

```lean
theorem hmsosPhysicalCommonRootMeasure_displacement (β : ℝ) (n Θ₁ Θ₂ : ℕ+):
 (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map (fun p => p.2 0-p.1 0) =
 hmsosPhysicalRootDisplacementMeasure β n Θ₁ Θ₂
```

-/
