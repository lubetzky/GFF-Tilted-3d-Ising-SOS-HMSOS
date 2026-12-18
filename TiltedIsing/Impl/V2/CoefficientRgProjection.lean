-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.LocalGffLimit
public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.Probability.SeparatedIncrementVariance

/-!
# The strengthened projection of Theorem 5.1 Source: the paper, Theorem 5.1 [`thm:coefficient-rg`] with its local Sobolev clause, and the tightness argument in the proof of Corollary 5.57 [`cor:height-covariance-limit`]. `DiagonalLocalLimitStatement` is proved
as `diagonalLocalLimitStatement`, and `coefficientRgTheoremV2_of_core` derives
`CoefficientRgTheoremV2` from `CoefficientRgCoreV2` and `DiagonalLocalLimitStatement`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Transfer

/-- `SectorHeightCore` together with the GFF limit in `H^{-s}_loc` modulo constants for every
`s > 0` (Theorem 5.1 [`thm:coefficient-rg`]), through `LocalGffLimit`. -/
def SectorHeightV2 (F : Family) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
    ∃ hb : β ∈ (F.D.slice β).betaRange, ∃ ν : StationaryErgodicLozengeLaw,
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hx β) ν ∧
      HmsosMixingLozengeLaw ν ∧ HmsosDiagonalHeightSecondMoment ν ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) (σ ^ 2)
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L ∧
        HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) σ L ∧
        LocalGffLimit (hmsosDiagonalHeightLaw ν) σ L

/-- The strengthened projection of Theorem 5.1 consumed by Theorems 1 and 2. -/
def CoefficientRgTheoremV2 : Prop :=
  ∀ F : Family, Admissible F → SectorHeightV2 F ∧ ∀ m, F.marks = some m → WitnessTail F m

/-- The generic diagonal local Sobolev limit: a rooted law with stationary
increments, two-sided logarithmic variance `σ²` in the chart `L` and the finite-test GFF limit
`σ · GFF ∘ L` converges in `H^{-s}_loc` modulo constants for every `s > 0`. -/
def DiagonalLocalLimitStatement : Prop :=
  ∀ (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
    (∀ᵐ f ∂(μ : Measure (ℤ × ℤ → ℤ)), coefficientRgCenteredHeight μ 0 f = 0) →
    TiltedIsing.Impl.Probability.StationaryLatticeIncrements (μ : Measure (ℤ × ℤ → ℤ))
      (fun h x => (h x : ℝ)) →
    CoefficientRgLogHeightVariance μ (σ ^ 2) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L →
    HasGFFScalingLimit μ σ L → LocalGffLimit μ σ L

/-- Sanity check: the strengthened projection implies the core projection. -/
theorem coefficientRgCoreV2_of_v2 (h : CoefficientRgTheoremV2) : CoefficientRgCoreV2 := by
  intro F hF
  refine ⟨?_, (h F hF).2⟩
  filter_upwards [(h F hF).1] with β hβ
  intro x y hx
  obtain ⟨hb, ν, h1, h2, h3, σ, hσ, L, hv, hg, _⟩ := hβ x y hx
  exact ⟨hb, ν, h1, h2, h3, σ, hσ, L, hv, hg⟩

end TiltedIsing.V2

end
