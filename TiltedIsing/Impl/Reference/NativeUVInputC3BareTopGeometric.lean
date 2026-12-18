-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopScale
import Mathlib.Tactic

/-! # Geometric normalization of the connected partial top -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

private theorem partialTop_factorial_le (r q : ℕ) :
    ((r+q-2).factorial : ℝ) ≤ 2^(r+q)*r.factorial*q.factorial := by
  have hmono : ((r+q-2).factorial : ℝ) ≤ (r+q).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
  have hchoose : ((r+q).choose q : ℝ) ≤ 2^(r+q) := by
    exact_mod_cast Nat.choose_le_two_pow (r+q) q
  have hfact : ((r+q).choose q : ℝ)*r.factorial*q.factorial = (r+q).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r q
  rw [← hfact] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hchoose (by positivity)) (by positivity))

private theorem partialTop_factorial_factor_le (r q : ℕ) :
    ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ *
      ENNReal.ofReal (((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q)) ≤ 1 := by
  rw [← ofReal_norm, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul, div_le_one (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2 : ℝ)^(r+q)*r.factorial*q.factorial := partialTop_factorial_le r q
    _ = (r.factorial : ℝ)*q.factorial*2^(r+q) := by ring

/-- After using the two polarization factorials, the connected order
`(r,q)` costs only a coupling power, a source power, and the scalar
engineering factor. The use of `max 1 (C/1700)` includes small line costs. -/
theorem nativeUVC3PartialTop_orderBudget_le (r q : ℕ) (C B V t : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hV : 0 ≤ V) :
    let D := max 1 (C/1700)
    ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ *
        ENNReal.ofReal (V^r) * (2 : ℝ≥0∞)^q *
        ENNReal.ofReal ((((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q)) *
          ((C/1700)^(r+q-1) * B^(4*r+2*q))) *
        ENNReal.ofReal (t^2/t^q) ≤
      ENNReal.ofReal ((D*V*B^4)^r) * ENNReal.ofReal ((2*D*B^2)^q) *
        ENNReal.ofReal (t^2/t^q) := by
  intro D
  have hD : 1 ≤ D := le_max_left _ _
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hpow : (C/1700)^(r+q-1) ≤ D^(r+q) :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  rw [ENNReal.ofReal_mul (by positivity)]
  calc
    _ = (‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ *
          ENNReal.ofReal (((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q))) *
        (ENNReal.ofReal (V^r) * (2 : ℝ≥0∞)^q *
          ENNReal.ofReal ((C/1700)^(r+q-1) * B^(4*r+2*q))) *
        ENNReal.ofReal (t^2/t^q) := by ac_rfl
    _ ≤ (1 * (ENNReal.ofReal (V^r) * (2 : ℝ≥0∞)^q *
          ENNReal.ofReal (D^(r+q) * B^(4*r+2*q)))) *
        ENNReal.ofReal (t^2/t^q) := by
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' (partialTop_factorial_factor_le r q)
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hpow (by positivity)))
    _ = _ := by
      rw [one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply congrArg (· * ENNReal.ofReal (t^2/t^q))
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      rw [pow_add D, pow_add B, pow_mul B 4, pow_mul B 2]
      simp only [mul_pow]
      ring

/-- At a fixed source order, the engineering factor cancels the source
fugacity and scale normalization, including the case of zero sources. -/
theorem nativeUVC3PartialTop_normalize (r q : ℕ) (t γ ρ x y : ℝ)
    (ht : 0 < t) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((t^2)⁻¹) *
        ((ENNReal.ofReal γ)^r * (ENNReal.ofReal (ρ*t))^q *
          (ENNReal.ofReal (x^r) * ENNReal.ofReal (y^q) * ENNReal.ofReal (t^2/t^q))) =
      (ENNReal.ofReal (γ*x))^r * (ENNReal.ofReal (ρ*y))^q := by
  repeat rw [← ENNReal.ofReal_pow (by positivity)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have he : (t^2)⁻¹ * (t^2/t^q * t^q) = 1 := by
    field_simp
  rw [mul_pow ρ t, mul_pow γ x, mul_pow ρ y]
  calc
    _ = ((t^2)⁻¹ * (t^2/t^q * t^q)) * (γ^r*x^r*(ρ^q*y^q)) := by ring
    _ = _ := by rw [he, one_mul]

private theorem partialTop_tsum_split (f : ℕ → ℝ≥0∞) :
    (∑' n, f n) = f 0 + ∑' n, f (n+1) :=
  tsum_eq_zero_add' (ENNReal.summable (f := fun n => f (n+1)))

private theorem partialTop_tsum_split_two (f : ℕ → ℝ≥0∞) :
    (∑' n, f n) = f 0 + f 1 + ∑' n, f (n+2) := by
  calc
    _ = f 0 + ∑' n, f (n+1) := partialTop_tsum_split f
    _ = f 0 + (f 1 + ∑' n, f (n+2)) :=
      congrArg (f 0 + ·) (partialTop_tsum_split (fun n => f (n+1)))
    _ = _ := (add_assoc _ _ _).symm

private theorem partialTop_sourceRow_zero (x y : ℝ≥0∞) :
    (∑' q : ℕ, if 2 ≤ 0+q then x^0*y^q else 0) =
      y^2 * ∑' q : ℕ, y^q := by
  let f (q : ℕ) := if 2 ≤ 0+q then x^0*y^q else 0
  change (∑' q, f q) = _
  have hf₀ : f 0 = 0 := rfl
  have hf₁ : f 1 = 0 := rfl
  have hf (q : ℕ) : f (q+2) = y^2*y^q := by
    unfold f
    rw [ite_eq_left (by omega), pow_zero, one_mul, pow_add, mul_comm]
  rw [partialTop_tsum_split_two f]
  simp only [hf₀, hf₁, hf, zero_add, ENNReal.tsum_mul_left]

private theorem partialTop_sourceRow_one (x y : ℝ≥0∞) :
    (∑' q : ℕ, if 2 ≤ 1+q then x^1*y^q else 0) =
      (x*y) * ∑' q : ℕ, y^q := by
  let f (q : ℕ) := if 2 ≤ 1+q then x^1*y^q else 0
  change (∑' q, f q) = _
  have hf₀ : f 0 = 0 := rfl
  have hf (q : ℕ) : f (q+1) = (x*y)*y^q := by
    unfold f
    rw [ite_eq_left (by omega), pow_one, pow_succ]
    ac_rfl
  rw [partialTop_tsum_split f]
  simp only [hf₀, hf, zero_add, ENNReal.tsum_mul_left]

/-- The geometric majorant of the bare connected terms starts at total
order two. Both activity radii can therefore be made small after the
degree and line budgets are fixed. -/
theorem nativeUVC3PartialTop_connectedOrders_le (x y : ℝ≥0∞)
    (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    (∑' r : ℕ, ∑' q : ℕ, if 2 ≤ r+q then x^r*y^q else 0) ≤
      4*(x^2+x*y+y^2) := by
  have hgeo (z : ℝ≥0∞) (hz : z ≤ 1/2) : (∑' n : ℕ, z^n) ≤ 2 := by
    refine (ENNReal.tsum_le_tsum (fun n => pow_le_pow_left' hz n)).trans ?_
    rw [ENNReal.tsum_geometric]
    norm_num
  let g (r : ℕ) := ∑' q : ℕ, if 2 ≤ r+q then x^r*y^q else 0
  change (∑' r, g r) ≤ _
  rw [partialTop_tsum_split_two g]
  have htail : (∑' r, g (r+2)) = x^2*((∑' r : ℕ, x^r)*(∑' q : ℕ, y^q)) := by
    unfold g
    simp_rw [show ∀ r q : ℕ, 2 ≤ r+2+q from fun r q => by omega, ite_true,
      pow_add x, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    ac_rfl
  rw [show g 0 = _ from partialTop_sourceRow_zero x y,
    show g 1 = _ from partialTop_sourceRow_one x y, htail]
  calc
    _ ≤ y^2*2+(x*y)*2+x^2*(2*2) :=
      add_le_add (add_le_add (mul_le_mul' le_rfl (hgeo y hy)) (mul_le_mul' le_rfl (hgeo y hy)))
        (mul_le_mul' le_rfl (mul_le_mul' (hgeo x hx) (hgeo y hy)))
    _ ≤ y^2*4+(x*y)*4+x^2*(2*2) := by gcongr <;> norm_num
    _ = _ := by ring

end TiltedIsing.Impl.Reference
