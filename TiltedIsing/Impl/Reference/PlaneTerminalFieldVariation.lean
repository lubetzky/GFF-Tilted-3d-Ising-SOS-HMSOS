-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalFieldFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthRequest
import Mathlib.Tactic

/-! # Paying the change of the incoming terminal divisor with the degree reserve -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem terminal_invPower_sub_le (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hIx : ‖x⁻¹‖ ≤ 201/200) (hIy : ‖y⁻¹‖ ≤ 201/200)
    (k : ℕ) :
    ‖x⁻¹^k - y⁻¹^k‖ ≤ (51*‖x-y‖) * ((24/25 : ℝ)^2)⁻¹^k := by
  let r : ℝ := 201/200
  let d : ℝ := (24/25)^2
  let q := d*r
  have hd : 0 < d := by norm_num [d]
  have hq : 0 ≤ q := by norm_num [q, d, r]
  have hq₁ : q < 1 := by norm_num [q, d, r]
  have hGeom : k * q^k ≤ 50 := by
    calc
      _ = ∑ _ ∈ Finset.range k, q^k := by simp
      _ ≤ ∑ j ∈ Finset.range k, q^j :=
        Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one hq hq₁.le (Finset.mem_range.mp hj).le
      _ ≤ ∑' j : ℕ, q^j :=
        (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun j _ => pow_nonneg hq j)
      _ ≤ 50 := by rw [tsum_geometric_of_lt_one hq hq₁]; norm_num [q, d, r]
  have hBound : ‖x⁻¹^k - y⁻¹^k‖ * d^k ≤ 51 * ‖x-y‖ := by
    refine (mul_le_mul_of_nonneg_right
      (item5_norm_invPower_sub_le hx hy (show 0 ≤ r by norm_num [r]) hIx hIy k)
        (pow_nonneg hd.le k)).trans ?_
    change (k : ℝ) * r^(k+1) * ‖x-y‖ * d^k ≤ _
    rw [show (k : ℝ) * r^(k+1) * ‖x-y‖ * d^k = (k * q^k) * (r * ‖x-y‖) by
      rw [pow_succ r, show q^k = d^k*r^k by rw [mul_pow]]; ring]
    exact (mul_le_mul_of_nonneg_right hGeom (by positivity : 0 ≤ r * ‖x-y‖)).trans
      (by dsimp [r]; linarith [norm_nonneg (x-y)])
  calc
    _ ≤ 51 * ‖x-y‖ * (d^k)⁻¹ := (le_mul_inv_iff₀ (pow_pos hd k)).mpr hBound
    _ = _ := by rw [inv_pow]

/-- At a common covariance and common incoming words, the absolute
terminal difference from the incoming field conversion costs one divisor
increment. The right-hand rows spend the reserve from width `ρ` to
`24ρ/25` on the marked root. -/
theorem nativePositionPlaneMarkedContactRow_incoming_difference_enorm_tsum_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (U : NativePositionWords labels) (l : NativePositionLocalLabel 1)
    (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hIx : ‖x⁻¹‖ ≤ 201/200) (hIy : ‖y⁻¹‖ ≤ 201/200) :
    let row (a : ℂ) := nativePositionPlaneMarkedContactRow labels G a U l
    (∑' τ, ‖row x τ - row y τ‖ₑ) ≤
      ENNReal.ofReal (51*‖x-y‖) * ∑' τ, ‖row ((24/25 : ℂ)^2) τ‖ₑ := by
  intro row
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro τ
  obtain ⟨p, hp⟩ := nativePositionPlaneMarkedContactRow_incoming_factor labels G U l τ
  let k := labels.degree 1 p/2
  change ∀ a : ℂ, row a τ = a⁻¹^k * row 1 τ at hp
  rw [hp x, hp y, hp ((24/25 : ℂ)^2), ← sub_mul, enorm_mul, enorm_mul, ← mul_assoc]
  apply mul_le_mul' _ le_rfl
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hD : ‖(((24/25 : ℂ)^2)⁻¹)^k‖ = (((24/25 : ℝ)^2)⁻¹)^k := by
    norm_num [norm_pow, norm_inv]
  rw [hD]
  exact terminal_invPower_sub_le x y hx hy hIx hIy k

end TiltedIsing.Impl.Reference.Packet7R1
