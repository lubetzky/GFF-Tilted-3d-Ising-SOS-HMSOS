-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftMinimizerBound
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftWeightedTests
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass

/-! # Uniform second displacement moment of the signed tree lift -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The second displacement moment of the signed minimizing lift costs
only the polynomial part of the original torus weight. The prefactor
depends on the number of slots and is independent of the period. -/
theorem finiteWindowTreeLift_displacementSq_le_of_torusMass
    {f m : ℕ} (L : ℝ) [Fact (0 < L)] (o i k : Slots f m) (μ : VM f m) :
    (∫⁻ x, ENNReal.ofReal (‖x i - x k‖^2)
      ∂(treeLift L o (referenceUV_wrappedCoefficientReanchor L o μ)).variation) ≤
      ENNReal.ofReal ((4 * (f + m : ℝ)^2)^2) *
        ∫⁻ x, referenceUV_torusSteinerWeight L 0 x ∂μ.variation := by
  classical
  let : Nonempty (Slots f m) := ⟨o⟩
  let A : ℝ := 4 * (f + m : ℝ)^2
  let W (x : Pos f m) := referenceUV_torusSteinerWeight L 0 x
  rw [← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable L 0)]
  apply finiteWindowTreeLift_weightedVariation_le_of_best L o μ
    (fun x => ENNReal.ofReal (A^2) * W x) (fun x => ENNReal.ofReal (‖x i - x k‖^2))
  · exact measurable_const.mul (referenceUV_torusSteinerWeight_measurable L 0)
  · fun_prop
  · intro x a ha
    let z (l : Slots f m) := referenceUV_toSquareTorus L (x l)
    let X := Finset.univ.image z
    let b := Metric.diam (X : Set (ReferenceUVSquareTorus L))
    have hb : 0 ≤ b := Metric.diam_nonneg
    have hRadius (l : Slots f m) : ‖referenceUV_wrapReanchor L o x l‖ ≤ b := by
      change ‖referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x l - x o))‖ ≤ b
      rw [referenceUV_squareCellLift_norm L (Fact.out : 0 < L)]
      have hz : referenceUV_toSquareTorus L (x l - x o) = z l - z o :=
        Prod.ext (AddCircle.coe_sub L (x l).1 (x o).1) (AddCircle.coe_sub L (x l).2 (x o).2)
      rw [hz, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
        (Finset.mem_image_of_mem z (Finset.mem_univ l))
        (Finset.mem_image_of_mem z (Finset.mem_univ o))
    have hBound := finiteWindowBest_displacement_le_of_wrappedRadius L o i k
      (referenceUV_wrapReanchor L o x) b hb hRadius a ha
    have hW : W x = ENNReal.ofReal ((1+b)^2) := by
      unfold W referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
      rfl
    rw [hW, ← ENNReal.ofReal_mul (sq_nonneg A)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBound.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
