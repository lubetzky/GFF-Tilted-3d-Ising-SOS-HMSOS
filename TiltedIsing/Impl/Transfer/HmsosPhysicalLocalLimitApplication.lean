-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmReferenceLaw
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitReconstructionConvergence
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDisplacementLaw

/-! # Application of physical reconstruction to the actual HMSOS laws

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. All fixed-window representation, patch, rooting,
physical covariance and decorated ergodicity obligations are proved in
the providers imported here. This file assembles those obligations.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Actual common-root physical local convergence, simultaneously for every window. -/
def HmsosPhysicalJointLocalLimit (β θ₁ θ₂ : ℝ)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))) : Prop :=
  ∀ hβ : 0 < β, ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    ∀ F : Finset HexCoord,
      Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
        (hmsosPhysicalPairWindow F)) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow F)))

/-- Any two simultaneous physical window limits are the same whole law. -/
theorem hmsosPhysicalJointLocalLimit_unique (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (μ ν : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hμ : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ)
    (hν : HmsosPhysicalJointLocalLimit β θ₁ θ₂ ν) : μ = ν := by
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  apply hmsosPhysicalPairMeasure_eq_of_windows
  intro F
  exact tendsto_nhds_unique (hμ hβ n Θ₁ Θ₂ hw F) (hν hβ n Θ₁ Θ₂ hw F)

/-- Reconstruction output before the quantitative tail-to-plane step.
The unique measure, its reference marginal, covariance, and sorting
support all concern the same actual decoded coupling. -/
theorem hmsosPhysicalLocalLimit_apply_reconstruction_of_statements
    (hjoint : HmsosJointDiagonalLimitStatement) (hwindow : HmsosJointWindowRealization) (hdiagonal : HmsosDiagonalGffStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ L : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw L ∧ HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
        (∀ i : Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
        ∃! μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
          HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ ∧
          (∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) ∧
          (∀ E : Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
            (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) →
              (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) E = 0 ∨ (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) Eᶜ = 0) ∧
          (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),p.1 0 = 0) ∧
          (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),(∀ x y : ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
            tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1) ∧
          (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
            (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
  obtain ⟨βj,hβj,hj⟩ := hjoint θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βd,hβd,hd⟩ := hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max βj βd,lt_of_lt_of_le hβj (le_max_left _ _),?_⟩
  intro β hβ
  have hβpos : 0 < β := lt_of_lt_of_le hβj ((le_max_left _ _).trans hβ)
  obtain ⟨observe,ho,Q,hQ,hunique⟩ := hj β ((le_max_left _ _).trans hβ)
  obtain ⟨L,hmix,hL,hρ,hgff⟩ := hd β ((le_max_right _ _).trans hβ)
  let M₀ : PlaneHoneycombMatching := ⟨fun _ => 2,fun _ _ _ => rfl,fun _ => rfl⟩
  have hconv := hQ.2.2 hβpos n Θ₁ Θ₂ hw
  have hmarg := hmsosPhysicalLocalLimit_referenceMarginal β θ₁ θ₂ hβpos n Θ₁ Θ₂ hw
    (fun k => observe (n k) (Θ₁ k) (Θ₂ k)) Q hconv.1 L hL
  have hvalid := hmsosValidPlanarDiagonalData_ae_of_window_realization
    hwindow β θ₁ θ₂ hβpos hθ₁ hθ₂ n Θ₁ Θ₂ hw observe ho Q hQ.1 hQ.2 M₀ L hmarg
  have hpos := hmsosCommonDiagonalConverges_palm_pos β θ₁ θ₂ observe Q hQ.2
  have hlocal : HmsosPhysicalJointLocalLimit β θ₁ θ₂ (hmsosDecodedPhysicalCoupling Q) := by
    intro hβ' n' Θ₁' Θ₂' hw' F
    exact hmsosPhysicalLocalLimit_couplingWindowConvergence observe ho β hβ' n' Θ₁' Θ₂' θ₁ θ₂
      hθ₁ hw' M₀ Q hvalid L hmarg hpos (hQ.2.2 hβ' n' Θ₁' Θ₂' hw').2 F
  refine ⟨L,hmix,hL,hρ,hmsosDecodedPhysicalCoupling Q,?_,?_⟩
  · exact ⟨hlocal,hmsosPhysicalLocalLimit_stationary_of_windowConvergence β hβpos n Θ₁ Θ₂ _
      (hlocal hβpos n Θ₁ Θ₂ hw),hmsosDecodedPhysicalCoupling_ergodic M₀ Q hQ.1 hvalid L hmarg hpos,
      hmsosDecodedPhysicalCoupling_reference_zero_ae M₀ Q hvalid L hmarg hpos,
      hmsosDecodedPhysicalCoupling_support M₀ Q hvalid L hmarg hpos,
      hmsosDecodedPhysicalCoupling_referenceLaw M₀ Q hvalid L hmarg hpos⟩
  · intro ν hν
    exact hmsosPhysicalJointLocalLimit_unique β θ₁ θ₂ hβpos hθ₁ hθ₂ ν _ hν.1 hlocal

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

### `hmsosPhysicalJointLocalLimit_unique`

```lean
theorem hmsosPhysicalJointLocalLimit_unique (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
 (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
 (μ ν : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hμ : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ)
 (hν : HmsosPhysicalJointLocalLimit β θ₁ θ₂ ν): μ = ν
```

### `hmsosPhysicalLocalLimit_apply_reconstruction_of_statements`

```lean
theorem hmsosPhysicalLocalLimit_apply_reconstruction_of_statements
 (hjoint: HmsosJointDiagonalLimitStatement) (hwindow: HmsosJointWindowRealization) (hdiagonal: HmsosDiagonalGffStatement)
 (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂):
 ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
 ∃ L: StationaryErgodicLozengeLaw,
 HmsosMixingLozengeLaw L ∧ HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
 (∀ i: Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
 ∃! μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
 HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ ∧
 (∀ v: HexCoord,MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) ∧
 (∀ E: Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
 (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) →
 (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) E = 0 ∨ (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) Eᶜ = 0) ∧
 (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),p.1 0 = 0) ∧
 (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),(∀ x y: ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
 tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1) ∧
 (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
 (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight
```

-/
