-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteConnectedBudget
import all TiltedIsing.Impl.RG.WardAbsoluteConnectedBudget
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The removed translation compensates exactly the second root's
inverse area in the ordinary engineering bound. -/
theorem wardTwoRoot_engineeringWeight_le {n : ℕ}
    (f k : Fin (n+2) → ℕ) (R A θ : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (w : Fin (n+2) → ℝ≥0∞) (orderFactor : ℂ) (inputScale : Fin (n+2) → ℂ) :
    let b (i : Fin (n+2)) := ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i)) *
      (‖inputScale i^(f i/2)‖ₑ * w i)
    let e (i : Fin (n+2)) := ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) *
      (‖inputScale i^(f i/2)‖ₑ * w i)
    ENNReal.ofReal (R^2) * ((∏ i, w i) *
      (‖orderFactor * ((n+1).factorial : ℂ)⁻¹ * ∏ i, inputScale i^(f i/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*(n+1)))) *
      ENNReal.ofReal (((n : ℕ).factorial : ℝ) / 4^((n+1)+1) * θ^(n+1) * A^(∑ i, f i))) ≤
    ‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^(n+1) *
      (b 0 * b 1 * ∏ i : Fin n, e i.succ.succ) := by
  intro b e
  have h := rootedConnected_engineeringWeight_le (Nat.succ_pos n) f k R A θ hR hA hθ w orderFactor inputScale
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  have hArea : ENNReal.ofReal (R^2) * e 1 = b 1 := by
    dsimp only [e, b]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm (R^2), div_mul_cancel₀ _ (by positivity)]
  change ENNReal.ofReal (R^2) * (‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^(n+1) *
    (b 0 * ∏ i : Fin (n+1), e i.succ)) = _
  rw [Fin.prod_univ_succ]
  calc
    _ = ‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^(n+1) *
        (b 0 * (ENNReal.ofReal (R^2) * e 1) * ∏ i : Fin n, e i.succ.succ) := by ac_rfl
    _ = _ := by rw [hArea]

private theorem wardTwoRoot_geometricWeight_sum_le (x : ℝ≥0∞) (hx : x ≤ 1/2) :
    (∑' n : ℕ, (n+1 : ℝ≥0∞) * x^n) ≤ 4 := by
  let r : ℝ := 1/2
  have hr : ‖r‖ < 1 := by norm_num [r]
  have hSum : HasSum (fun n : ℕ => ((n : ℝ)+1)*r^n) 4 := by
    have hn := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_lt_one
      (show 0 ≤ r by norm_num [r]) (show r < 1 by norm_num [r]))
    norm_num [r] at hn ⊢
    simpa only [add_mul, one_mul] using hn
  have hhalf : ENNReal.ofReal r = (1/2 : ℝ≥0∞) := by
    dsimp only [r]
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc
    _ ≤ ∑' n : ℕ, (n+1 : ℝ≥0∞) * (1/2)^n :=
      ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (pow_le_pow_left' hx _)
    _ = ENNReal.ofReal (∑' n : ℕ, ((n : ℝ)+1)*r^n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp only [r]; positivity) hSum.summable]
      apply tsum_congr
      intro n
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by dsimp only [r]; positivity),
        hhalf, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    _ = 4 := by rw [hSum.tsum_eq, ENNReal.ofReal_ofNat]

/-- Summing the two rooted inputs preserves both masses. The extra
order factor accounts for using the ordinary factorial in a connected
tuple with two marked vertices. -/
theorem wardTwoRoot_seriesMass_le_of_tupleRows
    {I H K : Type*} (e : I → ℝ≥0∞) (b : H → ℝ≥0∞) (c : K → ℝ≥0∞) (θ : ℝ≥0∞)
    (hSmall : θ * (∑' i, e i) ≤ 1/2)
    (mass : (n : ℕ) → H → K → (Fin n → I) → ℝ≥0∞)
    (hMass : ∀ n h k p, mass n h k p ≤
      (n+1 : ℝ≥0∞) * θ^(n+1) * (b h * c k) * ∏ i, e (p i)) :
    (∑' n : ℕ, ∑' h, ∑' k, ∑' p, mass n h k p) ≤
      4 * θ * (∑' h, b h) * (∑' k, c k) := by
  let E := ∑' i, e i
  let B := ∑' h, b h
  let C := ∑' k, c k
  let a (n : ℕ) := (n+1 : ℝ≥0∞) * (θ*E)^n
  have hOrder (n : ℕ) :
      (∑' h, ∑' k, ∑' p, mass n h k p) ≤ a n * (θ*B*C) := by
    calc
      _ ≤ ∑' h, ∑' k, ∑' p : Fin n → I,
          (n+1 : ℝ≥0∞) * θ^(n+1) * (b h * c k) * ∏ i, e (p i) :=
        ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun k =>
          ENNReal.tsum_le_tsum (hMass n h k)
      _ = _ := by
        simp only [ENNReal.tsum_mul_left, tsum_pi_product, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        calc
          _ = ∑' h, ∑' k, (a n * θ) * b h * c k := by
            apply tsum_congr
            intro h
            apply tsum_congr
            intro k
            simp only [a, E, mul_pow, pow_succ, mul_assoc, mul_left_comm, mul_comm]
          _ = ∑' h, (a n * θ * b h) * C := tsum_congr fun _ => ENNReal.tsum_mul_left
          _ = ∑' h, (a n * θ * C) * b h := tsum_congr fun _ => mul_right_comm _ _ _
          _ = _ := by
            rw [ENNReal.tsum_mul_left]
            simp only [B, mul_assoc, mul_left_comm, mul_comm]
  calc
    _ ≤ ∑' n, a n * (θ*B*C) := ENNReal.tsum_le_tsum hOrder
    _ = (∑' n, a n) * (θ*B*C) := ENNReal.tsum_mul_right
    _ ≤ 4 * (θ*B*C) := mul_le_mul' (wardTwoRoot_geometricWeight_sum_le (θ*E) hSmall) le_rfl
    _ = _ := by dsimp only [B, C]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
