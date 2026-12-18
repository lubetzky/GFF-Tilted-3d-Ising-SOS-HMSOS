-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSteinerPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftWeightedTests
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform

/-! # Steiner variation of the signed minimizing lift in canonical units -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters MeasureTheory
open scoped ENNReal BigOperators

private theorem moved_dilate {f m : ℕ} (L s : ℝ)
    (a : Slots f m → ℤ × ℤ) (x : Pos f m) :
    moved (s * L) a (s • x) = s • moved L a x := by
  funext i
  simp only [moved, Pi.smul_apply, smul_add, referenceUV_imageDisplacement, Prod.smul_mk,
    smul_eq_mul, mul_assoc]

private theorem cost_dilate {f m : ℕ} (s : ℝ) (hs : 0 < s)
    (t : Finset (ForestPair (Fin (f + m)))) (x : Pos f m) :
    cost t (s • x) = Real.sqrt s * cost t x := by
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Function.comp_apply, Function.comp_apply, Pi.smul_apply, Pi.smul_apply,
    ← smul_sub, planeNorm_smul, abs_of_pos hs, Real.sqrt_mul hs.le]
  rfl

private theorem best_dilate {f m : ℕ} (L s : ℝ) (hs : 0 < s) (o : Slots f m)
    (x : Pos f m) (a : Slots f m → ℤ × ℤ) (ha : a ∈ best L o x) :
    a ∈ best (s * L) o (s • x) := by
  obtain ⟨ha, t, ht, hmin⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ha, t, ht, ?_⟩
  intro b hb u hu
  rw [moved_dilate, moved_dilate, cost_dilate s hs, cost_dilate s hs]
  exact mul_le_mul_of_nonneg_left (hmin b hb u hu) (Real.sqrt_nonneg s)

private theorem planarSteinerWeight_dilated_reanchor {f m : ℕ} (κ s : ℝ)
    (o : Slots f m) (y : Pos f m) :
    referencePlanar_steinerWeight κ (s • referenceUV_reanchor o y) =
      referencePlanar_steinerWeight κ (s • y) := by
  have he : (s • referenceUV_reanchor o y) = fun i => (s • y) i + -(s • y o) := by
    funext i
    simp only [referenceUV_reanchor, Pi.smul_apply, sub_eq_add_neg, smul_add, smul_neg]
  rw [he]
  unfold referencePlanar_steinerWeight
  exact congrArg ENNReal.ofReal
    (steinerWeight_translate κ (s • y) (-(s • y o)))

/-- The signed tree lift retains a positive Steiner spatial price after
dilation and re-pinning. Its bound uses the original physical coefficient
at the dilated physical period, with no degree or period factor. -/
theorem finiteWindowTreeLift_dilatedSteinerVariation_le
    {f m : ℕ} (L s : ℝ) [Fact (0 < L)] [Fact (0 < s * L)] (hs : 0 < s)
    (j o : Slots f m) (μ : VM f m) (κ : ℝ) (hκ : 0 < κ) :
    (∫⁻ z, referencePlanar_steinerWeight (κ / 8) (s • referenceUV_reanchor o z)
      ∂(treeLift L j (referenceUV_wrappedCoefficientReanchor L j μ)).variation) ≤
      ENNReal.ofReal (2 + 12288 / κ^4) *
        ∫⁻ x, referenceUV_torusSteinerWeight (s * L) κ (s • x) ∂μ.variation := by
  let : Nonempty (Slots f m) := ⟨j⟩
  have hT : Measurable (fun x : Pos f m => referenceUV_torusSteinerWeight (s * L) κ (s • x)) :=
    (referenceUV_torusSteinerWeight_measurable (I := Slots f m) (s * L) κ).comp
      (measurable_const_smul s)
  have hP : Measurable (fun z : Pos f m =>
      referencePlanar_steinerWeight (κ / 8) (s • referenceUV_reanchor o z)) :=
    (referencePlanar_steinerWeight_measurable (I := Slots f m) (κ / 8)).comp
      ((measurable_const_smul s).comp (referenceUV_reanchor_measurable o))
  rw [← lintegral_const_mul _ hT]
  apply finiteWindowTreeLift_weightedVariation_le_of_best L j μ _ _
    (measurable_const.mul hT) hP
  intro x a ha
  let x₀ := referenceUV_wrapReanchor L j x
  have hpin : x₀ j = 0 := by
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x j - x j)) = 0
    rw [sub_self, show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 from rfl,
      referenceUV_squareCellLift_zero]
  have hbox (i : Slots f m) : ‖(s • x₀) i‖ ≤ s * L / 2 := by
    have hi : ‖x₀ i‖ ≤ L / 2 := by
      simpa only [x₀, referenceUV_wrapReanchor, Function.comp_apply, Metric.mem_closedBall,
        dist_zero_right] using
        referenceUV_squareCellLift_mem_closedBall L (referenceUV_relativeTorusPositions L j x i)
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hi hs.le
  have h := finiteWindowBest_planarSteinerWeight_le_torus (s * L) j (s • x₀)
    (by simp only [Pi.smul_apply, hpin, smul_zero]) hbox a (best_dilate L s hs j x₀ a ha) κ hκ
  rw [moved_dilate] at h
  change referencePlanar_steinerWeight (κ / 8)
    (s • referenceUV_reanchor o (moved L a x₀)) ≤
      ENNReal.ofReal (2 + 12288 / κ^4) * referenceUV_torusSteinerWeight (s * L) κ (s • x)
  rw [planarSteinerWeight_dilated_reanchor]
  refine h.trans_eq (congrArg ((ENNReal.ofReal (2 + 12288 / κ^4)) * ·) ?_)
  change referenceUV_torusSteinerWeight (s * L) κ (fun i => s • referenceUV_wrapReanchor L j x i) =
    referenceUV_torusSteinerWeight (s * L) κ (fun i => s • x i)
  exact referencePlanar_scaledTorusSteinerWeight_wrap L s κ j x

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
