-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint

/-! # Absolute tested quadratic bound from the empty band -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The empty-band coefficient has no connected two-source term. -/
theorem referenceUV_torusScalarDisplacementCoefficient_emptyBand
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    referenceUV_torusScalarDisplacementCoefficient r L hL M h 0 v χ j = 0 := by
  unfold referenceUV_torusScalarDisplacementCoefficient
  rw [referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L hL v hv,
    VectorMeasure.map_zero]

/-- The tested quadratic norm is exactly the difference with the empty band. -/
theorem referenceUV_torusTestedScalarDifferenceOrderMass_emptyBand
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    referenceUV_torusTestedScalarDifferenceOrderMass r L hL M h n 0 v F =
      referenceUV_torusTestedScalarOrderMass r L hL M h n v F := by
  unfold referenceUV_torusTestedScalarDifferenceOrderMass referenceUV_torusTestedScalarOrderMass
  simp only [referenceUV_torusScalarDisplacementCoefficient_emptyBand r L hL M h v hv, sub_zero]

/-- The absolute tested quadratic recurrence with the empty band as comparison. -/
theorem referenceUV_torusTestedScalarSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hn : h+(n:ℤ) ≤ M)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hF : Continuous F)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hpot : ∀ z, ‖v z‖ ≤ C)
    (K : ℝ≥0∞) (hK : ∀ z, ‖F z‖ₑ ≤ K) (κ : ℝ) (hκ : 0 ≤ κ)
    (γ B₀ T Y : ℝ≥0∞)
    (h₀ : referenceUV_torusTestedScalarDifferenceOrderMass 0 L hL M h n 0 v F ≤ B₀)
    (hTrace : (∑' r, γ^r*referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n 0 v κ) ≤ T)
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y)
    (hsmall : γ*64*Y ≤ 1/2) :
    (∑' r, γ^r*referenceUV_torusTestedScalarOrderMass r L hL M h n v F) ≤
      2*(B₀+γ*((9*ENNReal.ofReal C*K)*T)) := by
  have hA (r : ℕ) : referenceUV_torusTestedScalarOrderMass r L hL M h 0 v F = 0 := by
    rw [← referenceUV_torusTestedScalarDifferenceOrderMass_emptyBand r L hL M h 0 v F hv]
    simp [referenceUV_torusTestedScalarDifferenceOrderMass, referenceUV_torusScalarTestNorm_zero]
  have H := referenceUV_torusTestedScalarDifferenceSeries_le_of_traceMass L hL M h n 0 hn
    (by omega) v F hv hF hev C hC hpot K hK κ hκ γ B₀ T Y 0 ⊤ h₀ hTrace hY
    (by simp [hA]) le_top hsmall
  simpa only [referenceUV_torusTestedScalarDifferenceOrderMass_emptyBand _ L hL M h n v F hv,
    zero_mul, mul_zero, add_zero] using H

end TiltedIsing.Impl.RG
