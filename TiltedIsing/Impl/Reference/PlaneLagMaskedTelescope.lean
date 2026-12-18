-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedPaths
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Summing aligned marked rows with the direct carry removed -/

public section

open Finset
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Delete the same row addresses in the two signed observations and
in their per-row telescope. The absolute prices for the full rows
also bound the deleted-row sums. At zero lag the mask deletes the
direct carry. At positive lag it can be empty. -/
theorem lag_difference_le_of_masked_signed_telescope_enorm {ι : Type*} {Knext Kprev : ℂ}
    {next prev boundary : ι → ℂ} {marked : ℕ → ι → ℂ} {A η : ℝ} (j l : ℕ)
    (drop : ι → Prop) [DecidablePred drop]
    (hnext : HasSum (fun i => if drop i then 0 else next i) Knext)
    (hprev : HasSum (fun i => if drop i then 0 else prev i) Kprev)
    (htelescope : ∀ i, next i - prev i = boundary i + ∑ h ∈ range (j+1), marked h i)
    (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hboundary : ∑' i, ‖boundary i‖ₑ ≤
      ENNReal.ofReal (A*η*decay (1/8)^l*decay (5/8)^j))
    (hmarked : ∀ h ≤ j, ∑' i, ‖marked h i‖ₑ ≤
      ENNReal.ofReal (A*η*decay (1/8)^l*(decay (5/8)^(j-h)*decay (1/2)^h))) :
    ‖Knext - Kprev‖ ≤ A*η*decay (1/8)^l *
      (decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h)*decay (1/2)^h) := by
  let mask (f : ι → ℂ) (i : ι) := if drop i then 0 else f i
  have hMasked (f : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
      (h : ∑' i, ‖f i‖ₑ ≤ ENNReal.ofReal B) :
      Summable (fun i => ‖mask f i‖) ∧ ∑' i, ‖mask f i‖ ≤ B := by
    have h' : ∑' i, ‖mask f i‖ₑ ≤ ENNReal.ofReal B := by
      refine (ENNReal.tsum_le_tsum fun i => ?_).trans h
      by_cases hi : drop i <;> simp [mask, hi]
    refine ⟨tsum_enorm_ne_top_iff_summable_norm.mp
      ((h'.trans_lt ENNReal.ofReal_lt_top).ne), ?_⟩
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
    simpa only [ENNReal.tsum_toReal_eq (fun i => enorm_ne_top), toReal_enorm, ENNReal.toReal_ofReal hB] using hr
  have hTel (i : ι) : mask next i - mask prev i = mask boundary i +
      ∑ h ∈ range (j+1), mask (marked h) i := by
    by_cases hi : drop i
    · simp [mask, hi]
    · simpa only [mask, ite_eq_right hi] using htelescope i
  have hSrc : 0 ≤ decay (1/8)^l := pow_nonneg (decay_pos _).le _
  have hChg (k : ℕ) : 0 ≤ decay (5/8)^k := pow_nonneg (decay_pos _).le _
  have hHalf (k : ℕ) : 0 ≤ decay (1/2)^k := pow_nonneg (decay_pos _).le _
  have hCommon := mul_nonneg (mul_nonneg hA hη) hSrc
  exact lag_difference_le_of_signed_telescope j l hnext hprev hTel
    (hMasked boundary _ (mul_nonneg hCommon (hChg j)) hboundary)
    (fun h hh => hMasked (marked h) _ (mul_nonneg hCommon (mul_nonneg (hChg (j-h)) (hHalf h)))
      (hmarked h hh))

end TiltedIsing.Impl.Reference.Packet7R1
