-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareSpatial
import all TiltedIsing.Impl.Reference.GMT17NativeBareSpatial
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity

import Mathlib.Tactic

/-! # Bare reserve for the second diameter moment -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster
open scoped ENNReal

/-- The geometric bare valence budget also pays for the squared first
moment, uniformly across the physical periods. -/
theorem nativeCharged_bare_pinned_squareMoment_bound {R : ℝ} (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (v : ℝ), |v| * (8 * R) ^ 2 ≤ 1 →
      ∀ g : Fin (2 * (2 * pairCount n)),
        (∑ S : Finset (Fin (2 * (2 * pairCount n))),
          ENNReal.ofReal (if g ∈ S then
            ‖(monomialBasis (2 * pairCount n)).coord S
              (nativeChargedInput n (barePotential n v))‖ * R ^ S.card else 0) *
            nativeSupportMoment n S ^ 2) ≤ ENNReal.ofReal (B * |v|) := by
  classical
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨B, hB, h⟩ := nativeCharged_bare_rootedDegreeMass_bound
    (R := 4 * R) (by linarith)
  refine ⟨B, hB, fun n v hv g => ?_⟩
  let W := nativeChargedInput n (barePotential n v)
  let f (S : Finset (Fin (2 * (2 * pairCount n)))) :=
    if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S W‖ * (4 * R) ^ S.card else 0
  have hf (S) : 0 ≤ f S := by dsimp only [f]; split_ifs <;> positivity
  have ht : |v| * (2 * (4 * R)) ^ 2 ≤ 1 := by convert hv using 1 <;> ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h n v ht g))
  change _ ≤ ENNReal.ofReal (∑ S, f S)
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => hf S)]
  apply Finset.sum_le_sum
  intro S _
  dsimp only [f, nativeSupportMoment]
  split_ifs with hg
  · by_cases hS : (monomialBasis (2 * pairCount n)).coord S W = 0
    · simp [W, hS]
    · rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, mul_pow, mul_comm (4 ^ S.card)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR₀ _)
      have hk : S.card + 1 ≤ 2 ^ S.card := Nat.lt_two_pow_self
      have hr : ((S.card + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ S.card := by exact_mod_cast hk
      have hr' : (1 : ℝ) + S.card ≤ 2 ^ S.card := by
        simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hr
      have hdiam := bare_diam_le_card n v S hS
      have hpow := (add_le_add_right hdiam (1 : ℝ)).trans hr'
      have hsq (m : ℕ) : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul]
        norm_num
      exact (pow_le_pow_left₀ (by positivity) hpow 2).trans_eq (hsq S.card)
  · simp

end TiltedIsing.Impl.Reference.GMT17Native
