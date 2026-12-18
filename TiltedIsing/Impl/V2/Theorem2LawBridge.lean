-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem2Reduction

public section

open MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

/-- On the prescribed torus the coefficient RG sector measure and the pattern gas give the
same rooted height law. -/
theorem rgTypicalLawBridge : RgTypicalLawBridgeStatement := by
  classical
  unfold RgTypicalLawBridgeStatement
  intro D β hb ξ hξ c n Θ₁ Θ₂ hdiag
  dsimp only
  intro hShape hCoeff hk
  have hgeneral (T : RGTorusShape) (hT : T ∈ D.tori)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (hShape : T = hmsosRgTorusShape n Θ₁ Θ₂)
      (hCoeff : ∀ P, D.torusCoefficient β ξ T hT P = torusCoefficient c T P)
      (hk : ∃ M : RGTorusPerfectEdgeMatching T,
        rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂) :
      coefficientRgDiagonalSectorHeightMeasure D hb hξ n Θ₁ Θ₂ T hT hL hk =
        patternGasHeightLaw c n Θ₁ Θ₂ := by
    subst T
    let T := hmsosRgTorusShape n Θ₁ Θ₂
    have hWeight (M : RGTorusPerfectEdgeMatching T) :
        coefficientRgSectorWeight D hb hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) M =
          patternGasWeight c n Θ₁ Θ₂ M := by
      unfold coefficientRgSectorWeight patternGasWeight
      rw [show D.torusCoefficient β ξ T hT = torusCoefficient c T from funext hCoeff]
    have hMass (M : RGTorusPerfectEdgeMatching T) :
        coefficientRgSectorLaw D hb hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk M =
          (∑' N, patternGasWeight c n Θ₁ Θ₂ N)⁻¹ * patternGasWeight c n Θ₁ Θ₂ M := by
      unfold coefficientRgSectorLaw
      simp only [PMF.normalize_apply, hWeight]
      exact mul_comm _ _
    ext E hE : 1
    rw [coefficientRgDiagonalSectorHeightMeasure, coefficientRgDiagonalSectorHeightLaw,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, patternGasHeightLaw]
    simp only [Measure.smul_apply, Measure.sum_apply _ hE, Measure.dirac_apply' _ hE,
      smul_eq_mul, Set.indicator_apply, Set.mem_preimage]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro M
    split
    · simpa only [Pi.one_apply, mul_one] using hMass M
    · simp only [mul_zero]
  exact hgeneral _ (coefficientRgSelectedDiagonalTorus_mem D n Θ₁ Θ₂ hdiag)
    (coefficientRgSelectedDiagonalTorus_lattice D n Θ₁ Θ₂ hdiag) hShape hCoeff hk

end TiltedIsing.V2

end
