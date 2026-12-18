-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareContourMoment
import Mathlib.Tactic

/-! # Valence reserve of the physical native endpoint

The absolute rooted budget for each contour already includes its lift
diameter and multiplicity. A fixed exponential reserve in the number
of fields can be paid for by a single choice of the bare coupling.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Absorb a fixed exponential valence reserve into the bare smallness
condition while keeping one power of the coupling for the plaquette. -/
theorem activity_pow_mul_valence_le {k : ℕ} (hk : 2 ≤ k) {u A : ℝ}
    (hu₀ : 0 ≤ u) (hA₀ : 0 ≤ A) (hu : u * A ^ 2 ≤ 1) :
    u ^ (k - 1) * A ^ (2 * k) ≤ A ^ 4 * u := by
  let t := k - 2
  have hkt : k = t + 2 := by dsimp only [t]; omega
  have he₁ : k - 1 = t + 1 := by omega
  have he₂ : A ^ (2 * k) = (A ^ 2) ^ t * A ^ 4 := by
    conv_lhs => rw [hkt]
    rw [Nat.mul_add, pow_add, pow_mul A 2 t]
  calc
    _ = (A ^ 4 * u) * (u * A ^ 2) ^ t := by rw [he₁, he₂, mul_pow, pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hu)

/-- The first-moment budget, with any fixed exponential valence reserve
(A^{2k}), is summable on a period-independent coupling interval.
The factor (A^4 |v|) retains the linear order of the plaquette. -/
theorem bareContourAnchoredMoment_mul_valence_le (n k : ℕ) (v A : ℝ)
    (hk : 2 ≤ k) (hA : 1 ≤ A) (hv : |v| * A ^ 2 ≤ 1) :
    bareContourAnchoredMoment n k v * A ^ (2 * k) ≤
      (128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k) * (A ^ 4 * |v|) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hv₁ : |v| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg v) (one_le_pow₀ hA)).trans hv
  refine (mul_le_mul_of_nonneg_right (bareContourAnchoredMoment_le n k v (by omega) hv₁)
    (pow_nonneg hA₀ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (activity_pow_mul_valence_le hk (abs_nonneg v) hA₀ hv)
    (by positivity)

theorem bareContourAnchoredMoment_summable_with_valence (n : ℕ) (v A : ℝ)
    (hA : 1 ≤ A) (hv : |v| * A ^ 2 ≤ 1) :
    Summable fun k => bareContourAnchoredMoment n k v * A ^ (2 * k) := by
  rw [← summable_nat_add_iff 2]
  have h := (summable_nat_add_iff 2).2
    (bareContourAnchoredMoment_majorant_summable.mul_right (A ^ 4 * |v|))
  refine h.of_nonneg_of_le ?_ ?_
  · intro k
    apply mul_nonneg _ (pow_nonneg (zero_le_one.trans hA) _)
    unfold bareContourAnchoredMoment
    apply Finset.sum_nonneg
    intro dir _
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity
  · intro k
    exact bareContourAnchoredMoment_mul_valence_le n (k + 2) v A (by omega) hA hv

end TiltedIsing.Impl.Reference.GMT17Native
