-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBubbleMoment
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Cancellation of spatial UV bubbles on the central cell

A spatial quarter-turn changes the sign of the bubble and
central reflection preserves it. These two changes of variables give
the exact moments used when subtracting the Taylor polynomial of the
periodized potential.
-/

public section
open MeasureTheory Set
namespace TiltedIsing.Impl.RG

private theorem referenceUV_shell_rotate (L : ℝ) (hL : 0 < L) (M : ℕ)
    (j : ℤ) (ω : Bool) (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL M j ω x =
      -(if ω then Complex.I else -Complex.I) *
        referenceDensityFiniteTorusShellKernel L hL M j ω (x.2, -x.1) := by
  unfold referenceDensityFiniteTorusShellKernel
  let p : ℂ := -(if ω then Complex.I else -Complex.I)
  let f := fun k : ReferenceDensityRetainedMode L hL M =>
    Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
      referenceDensityShellPropagator L j ω k.1
  change ((L : ℂ)^2)⁻¹ * (∑ k, f k) = _
  rw [← Equiv.sum_comp (referenceDensityRetainedQuarterTurn L hL M) f]
  change ((L : ℂ)^2)⁻¹ * (∑ k : ReferenceDensityRetainedMode L hL M,
    Complex.exp (referenceDensityTorusRawFourierPhase L (referenceDensityQuarterTurn k.1) x) *
      referenceDensityShellPropagator L j ω (referenceDensityQuarterTurn k.1)) =
    p * (((L : ℂ)^2)⁻¹ * ∑ k : ReferenceDensityRetainedMode L hL M,
      Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (x.2,-x.1)) *
        referenceDensityShellPropagator L j ω k.1)
  rw [mul_left_comm p]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [referenceDensityShellPropagator_quarterTurn L hL]
  have hp : referenceDensityTorusRawFourierPhase L (referenceDensityQuarterTurn k.1) x =
      referenceDensityTorusRawFourierPhase L k.1 (x.2, -x.1) := by
    unfold referenceDensityTorusRawFourierPhase
    rw [referenceDensityShellMomentum_quarterTurn]
    simp only [referenceDensityTurnVector]
    congr 2
    ring
  rw [hp]
  dsimp [p]
  ring

/-- Reflection exchanges the two covariance factors of the bubble. -/
theorem referenceUV_spatialBubble_even (L : ℝ) (hL : 0 < L) (M : ℕ)
    (h : ℤ) (n : ℕ) (ω : Bool) :
    Function.Even (referenceUV_spatialBubble L hL M h n ω) := by
  intro x
  simp only [referenceUV_spatialBubble, neg_neg, mul_comm]

/-- Quarter-turn antisymmetry of the normalized spatial bubble. -/
theorem referenceUV_spatialBubble_rotate (L : ℝ) (hL : 0 < L) (M : ℕ)
    (h : ℤ) (n : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_spatialBubble L hL M h n ω (x.2, -x.1) =
      -referenceUV_spatialBubble L hL M h n ω x := by
  let p : ℂ := -(if ω then Complex.I else -Complex.I)
  have hp : p^2 = -1 := by cases ω <;> simp [p, Complex.I_sq]
  have hband (y : ℝ × ℝ) : referenceUV_spatialBand L hL M h n ω y =
      p * referenceUV_spatialBand L hL M h n ω (y.2, -y.1) := by
    rw [referenceUV_spatialBand, referenceUV_spatialBand, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => referenceUV_shell_rotate L hL M _ ω y)
  unfold referenceUV_spatialBubble
  rw [hband x, hband (-x)]
  have hneg : ((-x).2, -(-x).1) = -(x.2, -x.1) := rfl
  rw [hneg]
  calc
    _ = p^2 * (referenceUV_spatialBand L hL M h n ω (x.2, -x.1) *
      referenceUV_spatialBand L hL M h n ω (-(x.2, -x.1))) := by rw [hp]; ring
    _ = _ := by ring

private def referenceUV_rotateEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun x := (x.2, -x.1)
  invFun x := (-x.2, x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun x : ℝ × ℝ => (x.2, -x.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ℝ × ℝ => (-x.2, x.1))
    fun_prop

private theorem referenceUV_rotate_preserves_cell (L : ℝ) :
    MeasurePreserving referenceUV_rotateEquiv
      (volume.restrict (Metric.closedBall 0 (L/2)))
      (volume.restrict (Metric.closedBall 0 (L/2))) := by
  have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hvol : MeasurePreserving referenceUV_rotateEquiv volume volume :=
    hprod.comp Measure.measurePreserving_swap
  have hn (x : ℝ × ℝ) : ‖referenceUV_rotateEquiv x‖ = ‖x‖ := by
    simp [referenceUV_rotateEquiv, Prod.norm_def, max_comm]
  have heq : referenceUV_rotateEquiv ⁻¹' Metric.closedBall 0 (L/2) =
      Metric.closedBall 0 (L/2) := by
    ext x
    simp [dist_zero_right, hn]
  simpa only [heq] using hvol.restrict_preimage
    (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0 : ℝ × ℝ) (L/2)))

/-- The zeroth moment of the actual spatial band bubble vanishes. -/
theorem referenceUV_spatialBubble_integral_zero (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) :
    (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2),
      referenceUV_spatialBubble L hL M h n ω x) = 0 := by
  let f := referenceUV_spatialBubble L hL M h n ω
  have he := (referenceUV_rotate_preserves_cell L).integral_comp
    referenceUV_rotateEquiv.measurableEmbedding f
  have hf (x : ℝ × ℝ) : f (referenceUV_rotateEquiv x) = -f x :=
    referenceUV_spatialBubble_rotate L hL M h n ω x
  simp_rw [hf, integral_neg] at he
  exact neg_eq_self.mp he

/-- Both first moments vanish, since either real-linear coordinate
test is odd under reflection of the central cell. -/
theorem referenceUV_spatialBubble_firstMoment_zero (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (a : (ℝ × ℝ) →L[ℝ] ℂ) :
    (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2),
      a x * referenceUV_spatialBubble L hL M h n ω x) = 0 := by
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let f := fun x => a x * referenceUV_spatialBubble L hL M h n ω x
  have hpre : (fun x : ℝ × ℝ => -x) ⁻¹' B = B := by
    ext x
    simp [B, dist_zero_right]
  have hb : MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict B) (volume.restrict B) :=
    by
      have hp := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).restrict_preimage
        (measurableSet_closedBall : MeasurableSet B)
      change MeasurePreserving (fun x : ℝ × ℝ => -x)
        (volume.restrict ((fun x : ℝ × ℝ => -x) ⁻¹' B)) (volume.restrict B) at hp
      rwa [hpre] at hp
  have he := hb.integral_comp (measurableEmbedding_neg : MeasurableEmbedding
    (fun x : ℝ × ℝ => -x)) f
  have hf (x : ℝ × ℝ) : f (-x) = -f x := by
    simp [f, referenceUV_spatialBubble_even L hL M h n ω x]
  simp_rw [hf, integral_neg] at he
  exact neg_eq_self.mp he

end TiltedIsing.Impl.RG
