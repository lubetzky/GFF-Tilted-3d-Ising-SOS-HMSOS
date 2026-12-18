-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialSeries
public import TiltedIsing.Impl.RG.FirstSourcesPaidRooted
import Mathlib.Tactic

/-! # The spatial cost of the original free edge sources

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Each free edge has one dimer, so its spatial reserve
is exactly the common factor exp(12a), independent of its position.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl

/-- Constant multiplication commutes with aggregation on support fibers. -/
theorem firstSourceSupportActivity_mul {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (r : ℝ≥0∞) :
    firstTreeSupportActivity support (fun p => r*activity p) =
      fun S => r*firstTreeSupportActivity support activity S := by
  funext S
  exact ENNReal.tsum_mul_left

/-- The free part of the spatial envelope has its full, uniformly finite
rooted bound, including the original Gram and external convolution costs. -/
theorem firstSourceSpatialFree_rooted_bound
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d b a c Cg u v ρ : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (root : HexVertex) :
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstTreeSupportActivity
        (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val))
        (firstSourceCombinedSpatialActivity (fun e => Sum.inr e.val) L T D ζ d b a c
          (fun e => firstSourceFreeCoefficient D.weights twist A e.val) W B) S.val *
        rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
      ENNReal.ofReal ((Real.exp (12*a)*
        (6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u))*ρ) := by
  have he : firstSourceCombinedSpatialActivity (fun e : {e // e ∈ J} => Sum.inr e.val)
      L T D ζ d b a c (fun e => firstSourceFreeCoefficient D.weights twist A e.val) W B =
      fun e => ENNReal.ofReal (Real.exp (12*a)) * ENNReal.ofReal
        (firstTreePaddedPatchEnvelope (firstSourceFreePatch e.val) D ζ d b
          (2*Real.exp 1*c) (firstSourceFreeCoefficient D.weights twist A e.val) W B) := by
    funext e
    simp only [firstSourceCombinedSpatialActivity,firstSourceCombinedData,
      firstSourceCombinedPattern,firstSourceFreePattern_size,Nat.cast_one,mul_one]
    rw [mul_comm,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [he,firstSourceSupportActivity_mul]
  simp_rw [show ∀ x y z : ℝ≥0∞, x*y*z = x*(y*z) from mul_assoc,
    ENNReal.tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left
    (firstSourcePaidSupportActivity_rooted_bound D ζ d b (2*Real.exp 1*c) Cg u v ρ
      (by positivity) hv hρ hρ₁ W B hgram twist htwist J A hA root) bot_le).trans_eq
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

end TiltedIsing.Impl.RG
