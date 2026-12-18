-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement

/-!
# The core projection of Theorem 5.1

Source: the paper,
Theorem 5.1 [`thm:coefficient-rg`] and Corollary 5.57 [`cor:height-covariance-limit`]. Consumers: the four uniform model
applications and `CoefficientRgTheoremV2` (with the local limit `DiagonalLocalLimitStatement`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Transfer

/-- The `SectorHeight` with the common threshold placed before the slope (Theorem 5.1 [`thm:coefficient-rg`]),
and the logarithmic variance of the same law tied to the GFF parameters `σ, L`
(`cor:height-covariance-limit`; the identity in the variance slot encodes determinant one). -/
def SectorHeightCore (F : Family) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
    ∃ hb : β ∈ (F.D.slice β).betaRange, ∃ ν : StationaryErgodicLozengeLaw,
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hx β) ν ∧
      HmsosMixingLozengeLaw ν ∧ HmsosDiagonalHeightSecondMoment ν ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) (σ ^ 2)
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L ∧
        HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) σ L

/-- The core projection of Theorem 5.1 with its witness tails. -/
def CoefficientRgCoreV2 : Prop :=
  ∀ F : Family, Admissible F → SectorHeightCore F ∧ ∀ m, F.marks = some m → WitnessTail F m

/-- Sanity check: the core projection implies the `CoefficientRgTheorem`. -/
theorem coefficientRgTheorem_of_core (h : CoefficientRgCoreV2) : CoefficientRgTheorem := by
  intro F hF
  refine ⟨?_, (h F hF).2⟩
  intro x y hx
  filter_upwards [(h F hF).1] with β hβ
  obtain ⟨hb, ν, h1, h2, h3, σ, hσ, L, _, hg⟩ := hβ x y hx
  exact ⟨hb, ν, h1, h2, h3, σ, hσ, L, hg⟩

end TiltedIsing.V2

end
