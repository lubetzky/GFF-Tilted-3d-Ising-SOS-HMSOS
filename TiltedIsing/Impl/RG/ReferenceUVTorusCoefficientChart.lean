-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
public import TiltedIsing.Impl.RG.ReferenceUVTorusBBFPushforward
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Twist in the position charts of the reference coefficients

 Position differences are represented by real
lifts in a fundamental cell. Changing the lift of a fermion introduces
the image sign. The sign cancels on a density at a single site.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The actual normalized spatial band inherits the antiperiodic
twist of every summand on the common ambient Fourier carrier. -/
theorem referenceUV_spatialBand_add_image
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool)
    (x : ℝ × ℝ) (a : ℤ × ℤ) :
    referenceUV_spatialBand L hL M h n ω (x + (L * (a.1 : ℝ), L * (a.2 : ℝ))) =
      referenceDensityTorusImageSign a * referenceUV_spatialBand L hL M h n ω x := by
  unfold referenceUV_spatialBand
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => referenceTorus_finiteShell_add_image L hL M _ ω x a

/-- A nonzero band takes opposite values on two lifts of a torus
displacement. An ordinary quotient function cannot represent that
contraction in the original Fourier phase convention. -/
theorem referenceUV_spatialBand_not_pulledBack_of_ne_zero
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool)
    (x : ℝ × ℝ) (hx : referenceUV_spatialBand L hL M h n ω x ≠ 0) :
    ¬ ∃ G : ReferenceUVSquareTorus L → ℂ,
      referenceUV_spatialBand L hL M h n ω = G ∘ referenceUV_toSquareTorus L := by
  rintro ⟨G, hG⟩
  have hshift : referenceUV_spatialBand L hL M h n ω (x + (L,0)) =
      -referenceUV_spatialBand L hL M h n ω x := by
    simpa [referenceDensityTorusImageSign, Int.not_even_one] using
      referenceUV_spatialBand_add_image L hL M h n ω x ((1,0) : ℤ × ℤ)
  have hq : referenceUV_toSquareTorus L (x + (L,0)) =
      referenceUV_toSquareTorus L x := by
    apply Prod.ext
    · change ((x.1 + L : ℝ) : AddCircle L) = (x.1 : AddCircle L)
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · change ((x.2 + 0 : ℝ) : AddCircle L) = (x.2 : AddCircle L)
      rw [add_zero]
  have heq : referenceUV_spatialBand L hL M h n ω (x + (L,0)) =
      referenceUV_spatialBand L hL M h n ω x := by
    rw [hG]
    exact congrArg G hq
  apply hx
  exact (neg_eq_self.mp (hshift.symm.trans heq))

private theorem referenceUV_imageSign_sub (a b : ℤ × ℤ) :
    referenceDensityTorusImageSign (a-b) =
      referenceDensityTorusImageSign a * referenceDensityTorusImageSign b := by
  have hz (z : ℤ × ℤ) : referenceDensityTorusImageSign z = (-1 : ℂ) ^ (z.1 + z.2) := by
    rw [neg_one_zpow_eq_ite, referenceDensityTorusImageSign]
  simp only [hz, Prod.fst_sub, Prod.snd_sub]
  rw [show a.1 - b.1 + (a.2 - b.2) = (a.1+a.2)-(b.1+b.2) by ring,
    zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), div_eq_mul_inv, neg_one_zpow_eq_ite (n := b.1+b.2)]
  split_ifs <;> simp

/-- Independent changes of lift on the black and white endpoints are
diagonal row and column signs on the actual occurrence covariance. -/
theorem referenceUV_torusOccurrenceCovariance_add_images
    {p : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (χ χ' : Fin p → Bool) (x y : Fin p → ℝ × ℝ)
    (a b : Fin p → ℤ × ℤ) (i j : Fin p) :
    referenceUV_torusOccurrenceCovariance L hL M h n χ χ'
      (fun k => x k + (L * ((a k).1 : ℝ), L * ((a k).2 : ℝ)))
      (fun k => y k + (L * ((b k).1 : ℝ), L * ((b k).2 : ℝ))) i j =
      referenceDensityTorusImageSign (a i) *
        referenceUV_torusOccurrenceCovariance L hL M h n χ χ' x y i j *
        referenceDensityTorusImageSign (b j) := by
  classical
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hd : (x i + (L * ((a i).1 : ℝ), L * ((a i).2 : ℝ))) -
          (y j + (L * ((b j).1 : ℝ), L * ((b j).2 : ℝ))) =
        (x i-y j) + (L * (((a i-b j).1 : ℤ) : ℝ), L * (((a i-b j).2 : ℤ) : ℝ)) := by
      ext <;> push_cast [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [hd, referenceUV_spatialBand_add_image, referenceUV_imageSign_sub]
    ring
  · simp

end TiltedIsing.Impl.RG
