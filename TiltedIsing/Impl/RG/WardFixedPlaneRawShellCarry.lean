-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawWrappedTail
import TiltedIsing.Impl.RG.ReferenceUVTorusScaleParameters

/-! # Carry of the native signed defect across one shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

/-- The weighted variation of a sum is bounded by the sum of the two masses. -/
private theorem mass_add_le (T κ F R : ℝ) [Fact (0 < T)] (X Y : Rows) :
    mass T κ F R (fun f hf β r => X f hf β r + Y f hf β r) ≤
      mass T κ F R X + mass T κ F R Y := by
  unfold mass
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun f => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  split
  · rename_i hf
    simp only [dite_eq_left hf]
    rw [← Finset.sum_add_distrib]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun β _ => ?_)
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq ?_
    exact lintegral_add_measure _ _ _
  · rename_i hf
    simp [hf]

/-- Enlarging a nonnegative fermion fugacity can only increase the mass. -/
private theorem mass_mono_fugacity (T κ F G R : ℝ) [Fact (0 < T)]
    (hF : 0 ≤ F) (hFG : F ≤ G) (X : Rows) :
    mass T κ F R X ≤ mass T κ G R X := by
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => ?_
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hF hFG f)) le_rfl) le_rfl

/-- In the lower-scale norm the carried defect costs at most four times the
incoming norm. The remaining term measures the difference of the signed
torus and wrapped planar shell increments. -/
theorem unitStep_le_carry_add_increment (T a : ℝ) [Fact (0 < T)]
    (ht : 0 < T) (ha : 0 < a) (κ ε R : ℝ) (hε : 0 < ε) (n h : ℕ) :
    let A k := tor T a ht ha unitTop k n
    let B k := pl a unitTop k n
    let W := diff (diff (A h) (A (h+1))) (wrap T (diff (B h) (B (h+1))))
    D T a ht ha κ ε R unitTop n h ≤
      4 * D T a ht ha κ ε R unitTop n (h+1) +
        referenceUV_uvNormScale h * mass T κ (referenceUV_fermionFugacity ε h) R W := by
  intro A B W
  let V := diff (A (h+1)) (wrap T (B (h+1)))
  have hab : diff (A h) (wrap T (B h)) =
      (fun f hf β r => V f hf β r + W f hf β r) := by
    funext f hf β r
    simp only [V, W, diff, wrap, map_sub]
    abel
  have hs : (↑h : ℤ) = ((h+1 : ℕ) : ℤ)-1 := by omega
  have hscale : referenceUV_uvNormScale h = 4 * referenceUV_uvNormScale (h+1 : ℕ) := by
    rw [hs, referenceUV_uvNormScale_pred]
  have hpos (k : ℕ) : 0 ≤ referenceUV_fermionFugacity ε k :=
    div_nonneg (Real.sqrt_nonneg _) hε.le
  have hmono : referenceUV_fermionFugacity ε h ≤ referenceUV_fermionFugacity ε (h+1 : ℕ) := by
    conv_lhs => rw [hs, referenceUV_fermionFugacity_pred]
    exact div_le_self (hpos _) (Real.le_sqrt_of_sq_le (by norm_num))
  change referenceUV_uvNormScale h * mass T κ (referenceUV_fermionFugacity ε h) R
      (diff (A h) (wrap T (B h))) ≤
    4 * (referenceUV_uvNormScale (h+1 : ℕ) *
      mass T κ (referenceUV_fermionFugacity ε (h+1 : ℕ)) R V) +
      referenceUV_uvNormScale h * mass T κ (referenceUV_fermionFugacity ε h) R W
  rw [hab]
  refine (mul_le_mul' le_rfl (mass_add_le T κ _ R V W)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  rw [hscale, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mass_mono_fugacity T κ _ _ R (hpos h) hmono V))

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
