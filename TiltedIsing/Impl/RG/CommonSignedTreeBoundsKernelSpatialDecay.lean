-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickMass
public import TiltedIsing.Impl.RG.ShortMemorySpatialMultiplicity

import Mathlib.Tactic

/-! # Numerical normalization of positive sampled blocks

The jet order contributed by the sampler and the order already present
on the retained legs both count at the outgoing scale. Their sum supplies
the localization power in the vertex majorant.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- The literal gap between the two positive scales, even when the
sample skips several shells. -/
theorem wickSample_gap_ratio (D : InfraredShellData) (j g : ℕ) :
    infraredScale D (j + (g + 1)) / infraredScale D j =
      (2 : ℝ) ^ (-((g : ℝ) + 1)) := by
  have hs := D.dStar.property.ne'
  unfold infraredScale
  rw [pow_add, Real.rpow_neg (by norm_num)]
  have he : (2 : ℝ) ^ ((g : ℝ) + 1) = (2 : ℝ) ^ (g + 1 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [he]
  field_simp [hs]

/-- The engineering power, field-unit ratios and combined derivative
order give the same local decay as the positive vertex theorem.
The scale factor can be taken before summing any occurrence choices. -/
theorem wickSample_localDecay_le (f g m u : ℕ) (loss : ℝ)
    (horder : shortMemoryLocalizationGain f ≤ m + u)
    (ζ : Fin (g + 1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss) :
    (2 : ℝ) ^ ((2 - (f : ℝ) / 2) * ((g : ℝ) + 1)) *
      ‖(∏ i, ζ i) ^ f‖ *
      ((2 : ℝ) ^ (-((g : ℝ) + 1))) ^ (m + u) ≤
      shortMemoryVertexDecay loss f g := by
  have hr : 0 ≤ (2 : ℝ) ^ (-((g : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  have hr₁ : (2 : ℝ) ^ (-((g : ℝ) + 1)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    exact neg_nonpos.mpr (by positivity)
  have hz : ‖(∏ i, ζ i) ^ f‖ ≤ (2 : ℝ) ^ (loss * f * ((g : ℝ) + 1)) := by
    rw [norm_pow, norm_prod]
    calc
      _ ≤ (((2 : ℝ) ^ loss) ^ (g + 1)) ^ f := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (ζ i))
          (fun i _ => hζ i)
      _ = _ := by
        rw [← pow_mul, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  calc
    _ ≤ (2 : ℝ) ^ ((2 - (f : ℝ) / 2) * ((g : ℝ) + 1)) *
        (2 : ℝ) ^ (loss * f * ((g : ℝ) + 1)) *
          ((2 : ℝ) ^ (-((g : ℝ) + 1))) ^ shortMemoryLocalizationGain f := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (by norm_num) _))
        (pow_le_pow_of_le_one hr hr₁ horder) (pow_nonneg hr _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      unfold shortMemoryVertexDecay
      congr 1
      ring

/-- The factorial-normalized positive sum keeps every occurrence label.
This comparison also applies to the positive spatial block masses from
the sampled Wick history bound. -/
theorem wickSample_labelMass_le_of_normalized (F k f g : ℕ) (loss : ℝ) (hk : k ≤ F)
    (S : Finset (Fin k ↪ Fin F)) (mass : (Fin k ↪ Fin F) → ℝ)
    (hm : ∀ label ∈ S, mass label ≤ shortMemoryVertexDecay loss f g) :
    (∑ label ∈ S, ((F - k).factorial : ℝ) / (F.factorial : ℝ) * mass label) ≤
      shortMemoryVertexDecay loss f g := by
  have hw : 0 ≤ ((F - k).factorial : ℝ) / (F.factorial : ℝ) := by positivity
  calc
    _ ≤ ∑ _label ∈ S, ((F - k).factorial : ℝ) / (F.factorial : ℝ) *
        shortMemoryVertexDecay loss f g :=
      Finset.sum_le_sum (fun label hl => mul_le_mul_of_nonneg_left (hm label hl) hw)
    _ = (∑ _label ∈ S, ((F - k).factorial : ℝ) / (F.factorial : ℝ)) *
        shortMemoryVertexDecay loss f g := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * shortMemoryVertexDecay loss f g :=
      mul_le_mul_of_nonneg_right (shortMemory_restricted_occurrence_normalized F k hk S)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := one_mul _

end TiltedIsing.Impl.RG.Packet3
