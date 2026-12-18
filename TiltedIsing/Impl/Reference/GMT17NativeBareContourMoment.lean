-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Anchored first-moment budget for the native higher bare terms

For a word of k parallel bonds there are 2k choices of root occurrence
and one torus start for each given root occurrence and orientation.
Distances are bounded on the lifted word before reducing the fields.
The cycle activity costs at most one extra factor k+1.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- On the ordered lift of a bare contour, the taxicab distance from
any root occurrence to another leg is at most the number of bonds. -/
theorem contourOffset_firstMoment_le (dir : Bool) {k : ℕ} (i j : Fin (2 * k)) :
    |(contourOffset dir k i - contourOffset dir k j).1| +
      |(contourOffset dir k i - contourOffset dir k j).2| ≤ (k : ℤ) := by
  have hi : i.val / 2 < k := by omega
  have hj : j.val / 2 < k := by omega
  have hi' : ((i.val / 2 : ℕ) : ℤ) < k := by exact_mod_cast hi
  have hj' : ((j.val / 2 : ℕ) : ℤ) < k := by exact_mod_cast hj
  have hm₁ : ((i.val % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show i.val % 2 ≤ 1 by omega)
  have hm₂ : ((j.val % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show j.val % 2 ≤ 1 by omega)
  have hm : |((i.val % 2 : ℕ) : ℤ) - (j.val % 2 : ℕ)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> omega
  have hd : |((i.val / 2 : ℕ) : ℤ) - (j.val / 2 : ℕ)| ≤ (k : ℤ) - 1 := by
    apply abs_le.mpr
    constructor <;> omega
  cases dir
  · change |((i.val / 2 : ℕ) : ℤ) * 1 + (i.val % 2 : ℕ) * 0 -
        (((j.val / 2 : ℕ) : ℤ) * 1 + (j.val % 2 : ℕ) * 0)| +
      |((i.val / 2 : ℕ) : ℤ) * 0 + (i.val % 2 : ℕ) * 1 -
        (((j.val / 2 : ℕ) : ℤ) * 0 + (j.val % 2 : ℕ) * 1)| ≤ (k : ℤ)
    simp only [mul_one, mul_zero, add_zero, zero_add]
    omega
  · change |((i.val / 2 : ℕ) : ℤ) * 0 + (i.val % 2 : ℕ) * 1 -
        (((j.val / 2 : ℕ) : ℤ) * 0 + (j.val % 2 : ℕ) * 1)| +
      |((i.val / 2 : ℕ) : ℤ) * 1 + (i.val % 2 : ℕ) * 0 -
        (((j.val / 2 : ℕ) : ℤ) * 1 + (j.val % 2 : ℕ) * 0)| ≤ (k : ℤ)
    simp only [mul_one, mul_zero, add_zero, zero_add]
    omega

/-- Absolute activity bound for both open and winding bare contours. -/
theorem norm_contourActivity_le (n k : ℕ) (α : ℂ) (hk : 1 ≤ k) (hα : ‖α‖ ≤ 1) :
    ‖contourActivity n k α‖ ≤ ((k : ℝ) + 1) * ‖α‖ ^ (k - 1) := by
  rw [contourActivity_eq]
  split_ifs with h
  · subst k
    have hp : ‖α‖ ^ side n ≤ ‖α‖ ^ (side n - 1) :=
      pow_le_pow_of_le_one (norm_nonneg α) hα (by omega)
    calc
      _ ≤ ‖(side n : ℂ) * α ^ (side n - 1)‖ + ‖α ^ side n‖ := norm_add_le _ _
      _ ≤ (side n : ℝ) * ‖α‖ ^ (side n - 1) + ‖α‖ ^ (side n - 1) := by
        simp only [norm_mul, norm_pow, norm_natCast]
        exact add_le_add le_rfl hp
      _ = _ := by ring
  · rw [norm_pow]
    exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg α) _)
      (by linarith [show (0 : ℝ) ≤ k by positivity])

/-- Positive rooted budget before signed summation. The factor 16^k
allows the four choices of Majorana label at each of the 2k sites.
The first moment is bounded by 1+k on these lifts. -/
@[expose] noncomputable def bareContourAnchoredMoment (n k : ℕ) (v : ℝ) : ℝ :=
  ∑ dir : Bool, ∑ x : Site n, ∑ i : Fin (2 * k),
    if countContour dir k x ∧ reduceSite n (liftSite x + contourOffset dir k i) = 0 then
      ((k : ℝ) + 1) * 16 ^ k * ‖contourActivity n k (plaquetteActivity v)‖
    else 0

private theorem reduceSite_lift_add (n : ℕ) (x : Site n) (d : Position) :
    reduceSite n (liftSite x + d) = x + reduceSite n d := by
  have h : reduceSite n (liftSite x + d) = reduceSite n (liftSite x) + reduceSite n d :=
    Prod.ext (Int.cast_add (liftSite x).1 d.1) (Int.cast_add (liftSite x).2 d.2)
  rwa [reduceSite_lift] at h

private theorem one_start_per_root (n : ℕ) (d : Position) (w : ℝ) :
    (∑ x : Site n, if reduceSite n (liftSite x + d) = 0 then w else 0) = w := by
  classical
  simp [reduceSite_lift_add, add_eq_zero_iff_eq_neg]

theorem bareContourAnchoredMoment_le_activity (n k : ℕ) (v : ℝ) :
    bareContourAnchoredMoment n k v ≤
      (4 * (k : ℝ)) * (((k : ℝ) + 1) * 16 ^ k * ‖contourActivity n k (plaquetteActivity v)‖) := by
  classical
  let w : ℝ := ((k : ℝ) + 1) * 16 ^ k * ‖contourActivity n k (plaquetteActivity v)‖
  have hw : 0 ≤ w := by dsimp [w]; positivity
  calc
    _ ≤ ∑ dir : Bool, ∑ x : Site n, ∑ i : Fin (2 * k),
        if reduceSite n (liftSite x + contourOffset dir k i) = 0 then w else 0 := by
      unfold bareContourAnchoredMoment
      apply Finset.sum_le_sum
      intro dir _
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro i _
      by_cases h : reduceSite n (liftSite x + contourOffset dir k i) = 0
      · simp only [h, and_true, ite_true]
        split_ifs
        · exact le_rfl
        · exact hw
      · simp [h]
    _ = _ := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site n))), one_start_per_root,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring

/-- A period-independent majorant for the rooted higher bare contour
budget on |v| ≤ 1, with the actual full-row activity. -/
theorem bareContourAnchoredMoment_le (n k : ℕ) (v : ℝ) (hk : 1 ≤ k) (hv : |v| ≤ 1) :
    bareContourAnchoredMoment n k v ≤
      128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k * |v| ^ (k - 1) := by
  have hbare : ‖plaquetteActivity v‖ = |v| / 32 := by
    simp [plaquetteActivity, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have ha : ‖plaquetteActivity v‖ ≤ (1 / 32 : ℝ) := by
    rw [hbare]
    exact div_le_div_of_nonneg_right hv (by norm_num)
  have hα : ‖plaquetteActivity v‖ ≤ 1 := ha.trans (by norm_num)
  have hnorm := norm_contourActivity_le n k (plaquetteActivity v) hk hα
  have hpowv : ‖plaquetteActivity v‖ ^ (k - 1) =
      (1 / 32 : ℝ) ^ (k - 1) * |v| ^ (k - 1) := by
    rw [hbare, show (|v| : ℝ) / 32 = (1 / 32 : ℝ) * |v| by ring, mul_pow]
  rw [hpowv] at hnorm
  have hpow : (16 : ℝ) ^ k * (1 / 32 : ℝ) ^ (k - 1) = 32 * (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ (16 : ℝ), pow_succ (1 / 2 : ℝ)]
      calc
        _ = 16 * ((16 : ℝ) ^ k * (1 / 32 : ℝ) ^ k) := by ring
        _ = _ := by rw [← mul_pow]; norm_num; ring
  refine (bareContourAnchoredMoment_le_activity n k v).trans ?_
  calc
    _ ≤ (4 * (k : ℝ)) * (((k : ℝ) + 1) * 16 ^ k *
          (((k : ℝ) + 1) * ((1 / 32 : ℝ) ^ (k - 1) * |v| ^ (k - 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)
    _ = (4 * (k : ℝ)) * (((k : ℝ) + 1) ^ 2 *
        ((16 : ℝ) ^ k * (1 / 32 : ℝ) ^ (k - 1)) * |v| ^ (k - 1)) := by ring
    _ ≤ _ := by
      rw [hpow]
      calc
        _ ≤ (4 * ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 2 *
            (32 * (1 / 2 : ℝ) ^ k) * |v| ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

/-- The sum of the higher bare contours has a first-moment envelope of
order at least two at the origin in the coupling. -/
theorem bareContourAnchoredMoment_le_quadratic (n k : ℕ) (v : ℝ) (hk : 3 ≤ k) (hv : |v| ≤ 1) :
    bareContourAnchoredMoment n k v ≤
      128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k * |v| ^ 2 := by
  refine (bareContourAnchoredMoment_le n k v (by omega) hv).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg v) hv (show 2 ≤ k - 1 by omega)) (by positivity)

theorem bareContourAnchoredMoment_majorant_summable :
    Summable (fun k : ℕ => 128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3 (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  have hs := (summable_nat_add_iff 1).2 h
  convert hs.mul_left 256 using 1
  funext k
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
