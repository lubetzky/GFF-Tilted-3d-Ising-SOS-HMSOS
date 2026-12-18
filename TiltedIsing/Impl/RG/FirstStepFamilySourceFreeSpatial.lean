-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyMixed
public import TiltedIsing.Impl.RG.FirstStepFamilyFreeUniform
import Mathlib.Tactic

/-! # Paid spatial pure-source bound for a cutoff class

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The free-source cost is uniform
in the finite source set and can be bounded solely by class constants.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The free part of the spatial envelope has its full, uniformly finite
rooted bound, including the original Gram and external convolution costs. -/
theorem firstStepFamilySourceSpatialFree_rooted_bound
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (D : FirstStepFamilyData ι C) (member : ι) (a c Cg u v ρ : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (root : HexVertex) :
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstTreeSupportActivity
        (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val))
        (firstStepFamilySourceCombinedSpatialActivity (fun e => Sum.inr e.val) L T D member a c
          (fun e => firstSourceFreeCoefficient D.weights twist A e.val) W B) S.val *
        rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
      ENNReal.ofReal ((Real.exp (12*a)*
        (6*Real.exp (2*v)*firstStepFamilySourceFreeCost D member (2*Real.exp 1*c) Cg u))*ρ) := by
  have he : firstStepFamilySourceCombinedSpatialActivity (fun e : {e // e ∈ J} => Sum.inr e.val)
      L T D member a c (fun e => firstSourceFreeCoefficient D.weights twist A e.val) W B =
      fun e => ENNReal.ofReal (Real.exp (12*a)) * ENNReal.ofReal
        (firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e.val)
          (2*Real.exp 1*c) (firstSourceFreeCoefficient D.weights twist A e.val) W B) := by
    funext e
    simp only [firstStepFamilySourceCombinedSpatialActivity,firstSourceCombinedData,
      firstSourceCombinedPattern,firstSourceFreePattern_size,Nat.cast_one,mul_one]
    rw [mul_comm,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [he,firstSourceSupportActivity_mul]
  simp_rw [show ∀ x y z : ℝ≥0∞, x*y*z = x*(y*z) from mul_assoc,
    ENNReal.tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left
    (firstStepFamilySourcePaidSupportActivity_rooted_bound D member (2*Real.exp 1*c) Cg u v ρ
      (by positivity) hv hρ hρ₁ W B hgram twist htwist J A hA root) bot_le).trans_eq
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

end TiltedIsing.Impl.RG
