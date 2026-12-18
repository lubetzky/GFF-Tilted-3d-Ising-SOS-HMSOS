-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedNormalization

import Mathlib.Tactic

/-! # The degree price for covariance marks at the scalar birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The residual Gram factor at a covariance birth spends at most
one square root of the upper field normalization per incoming leg.
The mixed parent line estimate retains its cost for pinned sources. -/
theorem packet9_vacuumCovarianceBirth_colorFactor_le
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    {b s c₁ cΓ θ U : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hζ : ζ ≠ 0) (hU : 1 ≤ U) (hqr : r ≤ vacuumPairs d) :
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let n i := (d.family.words i).length
    let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
      else sineBranchDegreeWeight b s (n i)
    ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
      ENNReal.ofReal ((U * (cΓ * s)) ^ (vacuumPairs d - r)) *
      (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
          (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
        ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)) *
      (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹) ≤
    ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
      (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
        ∏ i, (Real.sqrt ((U * cΓ) / ‖ζ‖) / b) ^ n i) *
      ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) := by
  intro p n g
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  let N := vacuumPairs d - r
  rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hU₀ _)]
  rw [show ∀ (a b c e f : ENNReal), a * (b * c) * e * f = b * (a * c * e * f) by
    intros; ac_rfl]
  have hplain := packet9_vacuumTested_colorFactor d owner (θ := θ) ζ hb hs h₁ hΓ hζ hqr
  rw [hplain]
  rw [← ENNReal.ofReal_mul (pow_nonneg hU₀ _)]
  apply ENNReal.ofReal_le_ofReal
  have hdeg : (∑ i, n i) = vacuumPairs d + vacuumPairs d := by
    simp_rw [n, d.length]
    exact d.sum_degree_eq
  have hsqrt : (∏ i, Real.sqrt U ^ n i) = U ^ vacuumPairs d := by
    rw [Finset.prod_pow_eq_pow_sum, hdeg, ← two_mul, pow_mul, Real.sq_sqrt hU₀]
  have hparam : Real.sqrt ((U * cΓ) / ‖ζ‖) / b = Real.sqrt U * (Real.sqrt (cΓ / ‖ζ‖) / b) := by
    rw [mul_div_assoc, Real.sqrt_mul hU₀, mul_div_assoc]
  simp_rw [hparam, mul_pow, Finset.prod_mul_distrib, hsqrt]
  have hh : U ^ N ≤ U ^ vacuumPairs d :=
    pow_le_pow_right₀ hU (Nat.sub_le _ _)
  calc
    _ ≤ U ^ vacuumPairs d * _ := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51
end
