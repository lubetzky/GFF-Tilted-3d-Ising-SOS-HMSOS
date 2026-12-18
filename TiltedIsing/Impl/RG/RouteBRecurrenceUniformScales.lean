-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformReserves

import Mathlib.Tactic

/-! # Common spatial, degree and observation reserves for the scalar recurrence -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

/-- A single positive spatial rate works at every sourced order up to
the tested degree, and the observation threshold makes the first
tail shell a successor. -/
theorem packet9_uniformSpatialObservationReserves
    (D : InfraredShellData) (m : ℕ) {κWide : ℝ} (hκWide : 0 < κWide) :
    ∃ (k₀ : ℕ+) (θ κ τ : ℝ), 0 < θ ∧ 0 < κ ∧ 0 < τ ∧
      2 * θ ≤ 1 / 4 ∧ 2 * θ * (m : ℝ) ≤ 3 / 128 ∧
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide ∧
      ∀ (k : ℕ+), k₀ ≤ k → ∀ J : ℕ,
        (k : ℝ) * infraredScale D J < 2 → 0 < J := by
  let θ : ℝ := 1 / (128 * ((m : ℝ) + 1))
  let w := Real.sqrt (Real.sqrt 2)
  let u := θ * κWide / (4*w)
  have hθ : 0 < θ := by unfold θ; positivity
  have hw : 0 < w := by unfold w; positivity
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((2 : ℝ) / D.dStar.val)
  refine ⟨⟨k₀+1, Nat.succ_pos _⟩, θ, u, u, hθ, hu, hu, ?_, ?_, ?_, ?_⟩
  · change 2 * (1 / (128 * ((m : ℝ) + 1))) ≤ 1 / 4
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  · change 2 * (1 / (128 * ((m : ℝ) + 1))) * (m : ℝ) ≤ 3 / 128
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  · change (u+u)*w ≤ θ*κWide
    have he : u * (4*w) = θ * κWide := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he, mul_pos hθ hκWide]
  · intro k hk J hj
    by_contra h
    have hJ : J = 0 := by omega
    subst J
    have hd := D.dStar.property
    have hk' : ((k₀ : ℕ) : ℝ) ≤ (k : ℝ) := by
      have hi : k₀+1 ≤ (k : ℕ) := hk
      exact_mod_cast (show k₀ ≤ (k : ℕ) by omega)
    have hi : 2 < (k : ℝ) * D.dStar.val := (div_lt_iff₀ hd).1 (hk₀.trans_le hk')
    have hz : infraredScale D 0 = D.dStar.val := by simp [infraredScale]
    rw [hz] at hj
    exact (not_lt_of_ge hi.le) hj

/-- The common predecessor degree weight pays the unary, merger and
scalar mark reserves even after doubling the line and Gram prices. -/
theorem packet9_uniformDegreeReserves {b c x y : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hdegree : 4 * (Real.sqrt c / b) ≤ 9 / 100)
    (hx : 95 / 96 ≤ x) (hx' : x ≤ 97 / 96) (hy : 95 / 96 ≤ y) (hy' : y ≤ 97 / 96) :
    1 / Real.sqrt (2*x) + Real.sqrt c / b ≤ 4 / 5 ∧
    (17 / 16 : ℝ) * (1 / Real.sqrt (2*x) + Real.sqrt (2*c) / b) ≤ 4 / 5 ∧
    (17 / 16 : ℝ)^2 * (1 / Real.sqrt (2*x) + 4 * (Real.sqrt ((2*c)/x) / b)) ≤ 1 ∧
    4 * ((17 / 16 : ℝ) * (Real.sqrt ((2*c)/x) / b)) ≤ 1 / 2 ∧
    4 * (Real.sqrt ((max 1 (max x y) * (2*c)) / y) / b) ≤ 1 / 4 := by
  have hx₀ : 0 < x := (by norm_num : (0:ℝ) < 95/96).trans_le hx
  have hy₀ : 0 < y := (by norm_num : (0:ℝ) < 95/96).trans_le hy
  have hs : (7 / 5 : ℝ) ≤ Real.sqrt (2*x) := Real.le_sqrt_of_sq_le (by linarith)
  have hr : 1 / Real.sqrt (2*x) ≤ (5 / 7 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
    linarith
  have hmax : max 1 (max x y) ≤ (97 / 96 : ℝ) := max_le (by norm_num) (max_le hx' hy')
  have hdiv : (2*c)/x ≤ (9/4)*c := by
    apply (div_le_iff₀ hx₀).2
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hx)]
  have hdiv' : (max 1 (max x y) * (2*c)) / y ≤ (9/4)*c := by
    apply (div_le_iff₀ hy₀).2
    have h₁ := mul_le_mul_of_nonneg_right hmax (show 0 ≤ 2*c by positivity)
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hy)]
  have hnorm (p : ℝ) (hp : p ≤ (9/4)*c) : Real.sqrt p / b ≤ 27/800 := by
    have hsqrt := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9/4),
      show Real.sqrt (9/4) = (3/2 : ℝ) by rw [show (9/4:ℝ) = (3/2)^2 by norm_num,
        Real.sqrt_sq (by norm_num)]] at hsqrt
    have hh := div_le_div_of_nonneg_right hsqrt hb.le
    rw [mul_div_assoc] at hh
    linarith only [hh, hdegree]
  have hraw := hnorm (2*c) (by linarith only [hc])
  have hxnorm := hnorm _ hdiv
  have hynorm := hnorm _ hdiv'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hdegree, hr, hraw, hxnorm, hynorm]

end TiltedIsing.Impl.RG.Weak51
end
