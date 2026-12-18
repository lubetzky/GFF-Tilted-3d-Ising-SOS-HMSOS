-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.RG.ReferenceUVBubbleCancellation
import Mathlib.Tactic

/-! # Signed free bubble moments with the transported C.3 top cutoff -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem topBandMultiplier_quarterTurn (L : ℝ)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) (n : ℤ × ℤ) :
    nativeUVC3TopBandMultiplier L t h M w (referenceDensityQuarterTurn n) =
      -(if w then Complex.I else -Complex.I) * nativeUVC3TopBandMultiplier L t h M w n := by
  have hnorm : momentumNorm (referenceDensityShellMomentum L (referenceDensityQuarterTurn n)) =
      momentumNorm (referenceDensityShellMomentum L n) := by
    rw [referenceDensityShellMomentum_quarterTurn L n]
    simp [momentumNorm, referenceDensityTurnVector, add_comm]
  have htop : nativeUVC3TopCutoff L t M (referenceDensityQuarterTurn n) =
      nativeUVC3TopCutoff L t M n := by simp only [nativeUVC3TopCutoff, hnorm]
  have hbase : nativeUVC3ScaleCutoff L h (referenceDensityQuarterTurn n) =
      nativeUVC3ScaleCutoff L h n := by simp only [nativeUVC3ScaleCutoff, hnorm]
  unfold nativeUVC3TopBandMultiplier
  rw [htop, hbase, referenceDensityShellMomentum_quarterTurn L n,
    referenceDensityShellDispersion_quarterTurn, div_mul_eq_div_div]
  have hi : (if w then Complex.I else -Complex.I : ℂ)⁻¹ =
      -(if w then Complex.I else -Complex.I) := by cases w <;> simp [Complex.inv_I]
  rw [div_eq_mul_inv _ (if w then Complex.I else -Complex.I), hi]
  ring

/-- Quarter-turn covariance of the signed spatial band, with the exact
upper multiplier and the same active antiperiodic grid. -/
theorem nativeUVC3TopSpatialBand_quarterTurn (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL t h M w x =
      -(if w then Complex.I else -Complex.I) * nativeUVC3TopSpatialBand L hL t h M w (x.2,-x.1) := by
  let F (k : ReferenceDensityRetainedMode L hL (M+1)) :=
    nativeUVC3TopBandMultiplier L t h M w k.1 *
      Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x)
  change ((L : ℂ)^2)⁻¹ * (∑ k, F k) = _
  rw [← Equiv.sum_comp (referenceDensityRetainedQuarterTurn L hL (M+1)) F]
  unfold nativeUVC3TopSpatialBand
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change nativeUVC3TopBandMultiplier L t h M w (referenceDensityQuarterTurn k.1) *
    Complex.exp (referenceDensityTorusRawFourierPhase L (referenceDensityQuarterTurn k.1) x) = _
  have hp : referenceDensityTorusRawFourierPhase L (referenceDensityQuarterTurn k.1) x =
      referenceDensityTorusRawFourierPhase L k.1 (x.2,-x.1) := by
    unfold referenceDensityTorusRawFourierPhase
    rw [referenceDensityShellMomentum_quarterTurn L k.1]
    simp only [referenceDensityTurnVector]
    congr 2
    ring
  rw [hp, topBandMultiplier_quarterTurn L, mul_assoc]

/-- Opposite displacements carry the Wick sign in the equal-chirality
connected free quadratic scalar. -/
@[expose] noncomputable def nativeUVC3TopBubble (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) (x : ℝ × ℝ) : ℂ :=
  -(nativeUVC3TopSpatialBand L hL t h M w x * nativeUVC3TopSpatialBand L hL t h M w (-x))

/-- The finite signed bubble is a continuous function on the plane lifts. -/
theorem nativeUVC3TopBubble_continuous (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) :
    Continuous (nativeUVC3TopBubble L hL t h M w) := by
  unfold nativeUVC3TopBubble nativeUVC3TopSpatialBand referenceDensityTorusRawFourierPhase
  fun_prop

/-- The signed bubble reverses under a quarter-turn. -/
theorem nativeUVC3TopBubble_quarterTurn (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopBubble L hL t h M w (x.2,-x.1) = -nativeUVC3TopBubble L hL t h M w x := by
  let p : ℂ := -(if w then Complex.I else -Complex.I)
  have hp : p^2 = -1 := by cases w <;> simp [p, Complex.I_sq]
  have ha := nativeUVC3TopSpatialBand_quarterTurn L hL t h M w x
  have hb := nativeUVC3TopSpatialBand_quarterTurn L hL t h M w (-x)
  unfold nativeUVC3TopBubble
  rw [ha, hb]
  change -(_ * _) = -(-( (p * _) * (p * _)))
  rw [show ∀ a b : ℂ, p*a*(p*b) = p^2*(a*b) by intros; ring, hp,
    show ((-x).2, -(-x).1) = -(x.2,-x.1) from rfl]
  ring

private def topBubble_rotate : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun x := (x.2, -x.1)
  invFun x := (-x.2, x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun x : ℝ × ℝ => (x.2,-x.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ℝ × ℝ => (-x.2,x.1))
    fun_prop

/-- The free equal-chirality bubble has integral zero on the centered
cell at every cutoff, uniformly in the sense of an exact cancellation. -/
theorem nativeUVC3TopBubble_integral_zero (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) :
    (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), nativeUVC3TopBubble L hL t h M w x) = 0 := by
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  have hp : MeasurePreserving topBubble_rotate volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).comp Measure.measurePreserving_swap
  have hnorm (x : ℝ × ℝ) : ‖topBubble_rotate x‖ = ‖x‖ := by
    simp [topBubble_rotate, Prod.norm_def, max_comm]
  have he : topBubble_rotate ⁻¹' B = B := by ext x; simp [B, dist_zero_right, hnorm]
  have hc : MeasurePreserving topBubble_rotate (volume.restrict B) (volume.restrict B) := by
    have H := hp.restrict_preimage (measurableSet_closedBall : MeasurableSet B)
    change MeasurePreserving topBubble_rotate (volume.restrict (topBubble_rotate ⁻¹' B))
      (volume.restrict B) at H
    rwa [he] at H
  let f := nativeUVC3TopBubble L hL t h M w
  have hf (x : ℝ × ℝ) : f (topBubble_rotate x) = -f x := nativeUVC3TopBubble_quarterTurn L hL t h M w x
  have H := hc.integral_comp topBubble_rotate.measurableEmbedding f
  simp_rw [hf, integral_neg] at H
  exact neg_eq_self.mp H

/-- Reflection of the centered cell cancels every real-linear first
moment of the signed bubble. -/
theorem nativeUVC3TopBubble_firstMoment_zero (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (w : Bool) (a : (ℝ × ℝ) →L[ℝ] ℂ) :
    (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), a x * nativeUVC3TopBubble L hL t h M w x) = 0 := by
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let f := fun x => a x * nativeUVC3TopBubble L hL t h M w x
  have hpre : (fun x : ℝ × ℝ => -x) ⁻¹' B = B := by
    ext x
    simp [B, dist_zero_right]
  have hb : MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict B) (volume.restrict B) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).restrict_preimage
      (measurableSet_closedBall : MeasurableSet B)
    change MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict ((fun x : ℝ × ℝ => -x) ⁻¹' B))
      (volume.restrict B) at hp
    rwa [hpre] at hp
  have he := hb.integral_comp (measurableEmbedding_neg : MeasurableEmbedding
    (fun x : ℝ × ℝ => -x)) f
  have hf (x : ℝ × ℝ) : f (-x) = -f x := by
    simp only [f, nativeUVC3TopBubble, neg_neg, map_neg, neg_mul]
    rw [mul_comm (nativeUVC3TopSpatialBand L hL t h M w (-x)) _]
  simp_rw [hf, integral_neg] at he
  exact neg_eq_self.mp he

end TiltedIsing.Impl.Reference
