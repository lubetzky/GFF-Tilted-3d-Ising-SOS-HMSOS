-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsFlowOutputs
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CoefficientRgMatchedFlowUniform

/-! # Conditional assembly of Theorem 5.1 [`thm:coefficient-rg`]

The first-integration hypothesis-discharge remains the separate
FirstIntegrationHypothesisDischargeStatement in
CoefficientRgStatementsFirstIntegration; it is not a premise of a source
node or of this assembly. Source: §5.8 [`sec:rg-proof-completion`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology

/-- The proof of Theorem 5.1 [`thm:coefficient-rg`], §5.8 [`sec:rg-proof-completion`]. The dressed dispersion
matrix supplied by `thm:matched-bulk-flow` is taken at weights that move with `β` in the providers
(the tuned weights `ω(ρ, β)`, the canonical weights of the law); this supply is the uniform node
`MatchedBulkFlowUniformStatement`, listed next to the literal theorem. -/
def CoefficientRgCompletionFirstIntegrationStatement
    [LinearOrder FieldOccurrence] : Prop :=
  TorusFirstStepStatement ∧
    ConditionalRenormalizedTreesStatement ∧
    (∀ (base : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x}),
      CriticalFlowFixedDispersionStatement base κ) ∧
    MatchedBulkFlowStatement ∧
    MatchedBulkFlowUniformStatement

/-- Part (i) of Theorem 5.1 [`thm:coefficient-rg`]. In the proof of Theorem 5.1 in §5.8
[`sec:rg-proof-completion`], part (i) follows from Theorem 5.44 [`thm:fixed-sector-limit`],
Theorem 5.39 [`thm:canonical-local-limit`] and Theorem 5.34 [`thm:bulk-source-functional`]. The tuned
weights of the law carry a matched dispersion with zeros `±p(ρ)` (Proposition 5.40
[`prop:fixed-zero-tuning`], using Theorem 5.29 [`thm:matched-bulk-flow`]). -/
def CoefficientRgCompletionLocalLimitStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ MP : CoefficientRgMatchedFlowParameters,
    ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∃! ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν ∧
          (∀ i : Fin 3,
            lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
          CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) ν ∧
          ∃ weights : LiquidHoneycombWeights,
            CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
              (coefficientRgSlopeMemSlice hKrange hθ β) weights ν ∧
            (∃ response : CoefficientRgBulkSourceResponseData ν,
              response.C ≤ Cr ∧ s₀ ≤ response.s₀) ∧
            ∃ dispersion : CoefficientRgMatchedLinearDispersion,
              CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
                (coefficientRgSlopeMemSlice hKrange hθ β) MP weights dispersion

/-- Part (ii) of Theorem 5.1 [`thm:coefficient-rg`] in a weaker form, for every matched dispersion
at the canonical weights of the law. As in the proof of Theorem 5.1 in §5.8
[`sec:rg-proof-completion`], it combines Theorem 5.58 [`thm:dimer-height-gff`] with the
normalization of Corollary 5.57 [`cor:height-covariance-limit`]. The convergence in `H^{-s}_loc`
modulo constants is asserted only for `s > 1` (`HmsosHasLocalSobolevGffLimit … 1`), whereas
Theorem 5.1 gives every `s > 0`. -/
def CoefficientRgCompletionHeightGffStatement : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∀ MP : CoefficientRgMatchedFlowParameters,
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
      ∀ ν : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw ν →
        (∀ i : Fin 3,
          lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) →
        CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
          (coefficientRgSlopeMemSlice hKrange hθ β) ν →
        ∀ w : LiquidHoneycombWeights,
        CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
          (coefficientRgSlopeMemSlice hKrange hθ β) w ν →
        ∀ dispersion : CoefficientRgMatchedLinearDispersion,
        CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
          (coefficientRgSlopeMemSlice hKrange hθ β) MP w dispersion →
        ∃ (aStar : ℝ)
            (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          HmsosDiagonalCovarianceParameters
            (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
          TiltedIsing.HasGFFScalingLimit
            (hmsosDiagonalHeightLaw ν)
            (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld ∧
          HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw ν)
            (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld 1

/-!
## Completion steps and assembly

The verbatim Lean statements follow.

#### Verbatim: `CoefficientRgCompletionFirstIntegrationStatement`

```lean
def CoefficientRgCompletionFirstIntegrationStatement
    [LinearOrder FieldOccurrence] : Prop :=
  TorusFirstStepStatement ∧
    ConditionalRenormalizedTreesStatement ∧
    (∀ (base : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x}),
      CriticalFlowFixedDispersionStatement base κ) ∧
    MatchedBulkFlowStatement ∧
    MatchedBulkFlowUniformStatement
```

#### Verbatim: `CoefficientRgCompletionLocalLimitStatement`

```lean
def CoefficientRgCompletionLocalLimitStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ MP : CoefficientRgMatchedFlowParameters,
    ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∃! ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν ∧
          (∀ i : Fin 3,
            lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
          CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice hKrange hθ β) ν ∧
          ∃ weights : LiquidHoneycombWeights,
            CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
              (coefficientRgSlopeMemSlice hKrange hθ β) weights ν ∧
            (∃ response : CoefficientRgBulkSourceResponseData ν,
              response.C ≤ Cr ∧ s₀ ≤ response.s₀) ∧
            ∃ dispersion : CoefficientRgMatchedLinearDispersion,
              CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
                (coefficientRgSlopeMemSlice hKrange hθ β) MP weights dispersion
```

#### Verbatim: `CoefficientRgCompletionHeightGffStatement`

```lean
def CoefficientRgCompletionHeightGffStatement : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
      (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
    ∀ MP : CoefficientRgMatchedFlowParameters,
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
      ∀ ν : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw ν →
        (∀ i : Fin 3,
          lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) →
        CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
          (coefficientRgSlopeMemSlice hKrange hθ β) ν →
        ∀ w : LiquidHoneycombWeights,
        CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
          (coefficientRgSlopeMemSlice hKrange hθ β) w ν →
        ∀ dispersion : CoefficientRgMatchedLinearDispersion,
        CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
          (coefficientRgSlopeMemSlice hKrange hθ β) MP w dispersion →
        ∃ (aStar : ℝ)
            (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          HmsosDiagonalCovarianceParameters
            (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
          TiltedIsing.HasGFFScalingLimit
            (hmsosDiagonalHeightLaw ν)
            (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld ∧
          HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw ν)
            (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld 1
```
-/

end TiltedIsing.Impl.RG
end
