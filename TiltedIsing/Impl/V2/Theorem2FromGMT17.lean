-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.V2.Theorem2Reduction
import TiltedIsing.Impl.V2.CoefficientRgCoreSpine0ApprovedInputs
import TiltedIsing.Impl.V2.CoefficientRgProjectionOfCore
import TiltedIsing.Impl.V2.DiagonalLocalLimit
import TiltedIsing.Impl.V2.Theorem2Family
import TiltedIsing.Impl.V2.Theorem2LawBridge

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

/-- Theorem 2 from the GMT17 Proposition 10 input. -/
theorem rg_typical_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (θ₁ θ₂ c₀ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hc₀ : 0 < c₀)
    (ε R : ℝ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (c : ℝ → PlanePattern → ℝ) (hc : TypicalBounds c₀ ε R c) :
    ∀ᶠ β : ℝ in atTop, ∃ hb : 0 < β, ∃ ν : StationaryErgodicLozengeLaw,
      HmsosMixingLozengeLaw ν ∧
      (∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
        ConvergesLocally (fun n ↦ patternGasHeightLaw ⟨c β, (hc β hb).1, (hc β hb).2.1⟩
            n (Θ n).1 (Θ n).2)
          (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) ∧
      (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
        (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) s L ∧
        LocalGffLimit (hmsosDiagonalHeightLaw ν) s L :=
  rg_typical_of_v2Inputs
    (coefficientRgTheoremV2_of_core
      (coefficientRgCoreV2_of_GMT17Proposition10Input h12) diagonalLocalLimitStatement)
    rgTypicalFamilyAdmission rgTypicalLawBridge
      θ₁ θ₂ c₀ hθ₁ hθ₂ hc₀ ε R hε hR c hc

end TiltedIsing.V2
