-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairAllocation
import Mathlib.Tactic

/-! # Two-source arity summation -/

public section

namespace TiltedIsing.Impl.RG

/-- The carried pair sums with the ordinary mass ratio. A merger
uses two singleton bounds and consumes one scale factor before
the arity sum. -/
theorem sourceAllocation_twoSource_branchingMajorant_le {u X Y θ R lam : ℝ}
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hθ : 0 ≤ θ) (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hsmall : lam * u < 1) :
    let t := lam * u
    let A (r : ℕ) :=
      (lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        ((r + 2 : ℕ) * (X * u ^ (r + 1)) +
          ((r + 2 : ℕ) : ℝ) ^ 2 / 2 * (R * θ * Y ^ 2 * u ^ r))
    Summable A ∧ (∑' r, A r) ≤ X * (t / (1 - t)) + R * θ * Y ^ 2 * lam / (1 - t) := by
  intro t A
  have ht : 0 ≤ t := mul_nonneg hlam hu
  let M (r : ℕ) := X * t ^ (r + 1) + (R * θ * Y ^ 2 * lam) * t ^ r
  have hG : Summable (fun r : ℕ => t ^ r) := summable_geometric_of_lt_one ht hsmall
  have hM : Summable M := ((hG.comp_injective Nat.succ_injective).mul_left X).add
    (hG.mul_left (R * θ * Y ^ 2 * lam))
  have hA (r : ℕ) : A r ≤ M r := by
    have hp (n : ℕ) : lam ^ n * u ^ n = t ^ n := (mul_pow lam u n).symm
    have hr : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
    have hk : (0 : ℝ) < (r + 2 : ℕ) := by positivity
    have hl : (0 : ℝ) < (r + 1 : ℕ) := lt_of_lt_of_le zero_lt_one hr
    have hLin : (lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        ((r + 2 : ℕ) * (X * u ^ (r + 1))) ≤ X * t ^ (r + 1) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (mul_pos hk hl)).mpr
      rw [← hp]
      calc
        _ = (X * (lam ^ (r + 1) * u ^ (r + 1))) * (r + 2 : ℕ) := by ring
        _ ≤ ((X * (lam ^ (r + 1) * u ^ (r + 1))) * (r + 2 : ℕ)) * (r + 1 : ℕ) :=
          le_mul_of_one_le_right (by positivity) hr
        _ = _ := by ring
    have hQuad : (lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        (((r + 2 : ℕ) : ℝ) ^ 2 / 2 * (R * θ * Y ^ 2 * u ^ r)) ≤
        (R * θ * Y ^ 2 * lam) * t ^ r := by
      have hratio : ((r + 2 : ℕ) : ℝ) ^ 2 ≤
          2 * (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) := by
        have hc : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        push_cast
        nlinarith
      calc
        _ ≤ (lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
            ((((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * (R * θ * Y ^ 2 * u ^ r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith only [hratio]) (by positivity)) (by positivity)
        _ = _ := by
          rw [← hp, pow_succ]
          field_simp [hk.ne', hl.ne']
    unfold A M
    rw [mul_add]
    exact add_le_add hLin hQuad
  have hAS : Summable A := hM.of_nonneg_of_le (fun r => by unfold A; positivity) hA
  refine ⟨hAS, (hAS.tsum_le_tsum hA hM).trans_eq ?_⟩
  have hShift : (fun r : ℕ => t ^ (r + 1)) = fun r => t * t ^ r := by
    funext r
    rw [pow_succ']
  have hSucc : Summable (fun r : ℕ => t ^ (r + 1)) := hG.comp_injective Nat.succ_injective
  unfold M
  rw [Summable.tsum_add (hSucc.mul_left _)
    (hG.mul_left _), tsum_mul_left, tsum_mul_left, hShift, tsum_mul_left,
    tsum_geometric_of_lt_one ht hsmall]
  ring

end TiltedIsing.Impl.RG

end
