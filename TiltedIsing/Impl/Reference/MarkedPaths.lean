-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Signed telescoping and the two marked paths for the native lag shift -/

public section

open Finset

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- When two marked paths meet at shell `p`, the shared path spends
`1/8 + 5/8` out of the available `7/8`. The separate portions retain
their own unused exponents up to the meeting shell. -/
theorem two_path_reserve (j p t k : ℕ) (hp : p ≤ j) (ht : t ≤ p) (hk : k ≤ p) :
    decay (7 / 8) ^ (p - t) * decay (7 / 8) ^ (p - k) * decay (7 / 8) ^ (j - p) =
      (decay (1 / 8) ^ (j - t) * decay (5 / 8) ^ (j - k)) *
        (decay (3 / 4) ^ (p - t) * decay (1 / 4) ^ (p - k) * decay (1 / 8) ^ (j - p)) := by
  simp only [decay_pow, Nat.cast_sub hp, Nat.cast_sub ht, Nat.cast_sub hk,
    Nat.cast_sub (ht.trans hp), Nat.cast_sub (hk.trans hp),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Take the modulus only after the signed aligned coefficients have telescoped.
The boundary includes the folded initial source remainder when applicable. -/
theorem lag_difference_le_of_signed_telescope {ι : Type*} {Knext Kprev : ℂ}
    {next prev boundary : ι → ℂ} {marked : ℕ → ι → ℂ}
    {A η : ℝ} (j l : ℕ)
    (hnext : HasSum next Knext) (hprev : HasSum prev Kprev)
    (htelescope : ∀ i, next i - prev i = boundary i + ∑ h ∈ range (j + 1), marked h i)
    (hboundary : Summable (fun i => ‖boundary i‖) ∧
      ∑' i, ‖boundary i‖ ≤ A * η * decay (1 / 8) ^ l * decay (5 / 8) ^ j)
    (hmarked : ∀ h ≤ j, Summable (fun i => ‖marked h i‖) ∧
      ∑' i, ‖marked h i‖ ≤
        A * η * decay (1 / 8) ^ l * (decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h)) :
    ‖Knext - Kprev‖ ≤ A * η * decay (1 / 8) ^ l *
      (decay (5 / 8) ^ j + ∑ h ∈ range (j + 1), decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h) := by
  have hs (h : ℕ) (hm : h ∈ range (j + 1)) : Summable (marked h) :=
    (hmarked h (Nat.lt_succ_iff.mp (mem_range.mp hm))).1.of_norm
  have hdiff : Knext - Kprev =
      (∑' i, boundary i) + ∑ h ∈ range (j + 1), ∑' i, marked h i := by
    rw [← (hnext.sub hprev).tsum_eq]
    simp_rw [htelescope]
    rw [hboundary.1.of_norm.tsum_add (summable_sum hs), Summable.tsum_finsetSum hs]
  rw [hdiff, mul_add, mul_sum]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_tsum_le_tsum_norm hboundary.1).trans hboundary.2) ?_
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro h hm
  obtain ⟨hsum, hb⟩ := hmarked h (Nat.lt_succ_iff.mp (mem_range.mp hm))
  exact (norm_tsum_le_tsum_norm hsum).trans hb

end TiltedIsing.Impl.Reference.Packet7R1
