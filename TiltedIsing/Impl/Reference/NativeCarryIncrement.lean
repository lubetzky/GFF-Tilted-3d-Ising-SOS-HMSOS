-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeField
public import TiltedIsing.Impl.Reference.C3QuarticLimit
public import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Successive ordinary kinetic divisors and the direct carry -/

public section

open Finset

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG Packet7R1

/-- A signed comparison of adjacent ordinary kinetic readouts yields the
half-rate for the direct carry. The comparison separates the upper boundary,
the changes of quartic endpoints and the response to earlier scalar ratios.
The norm lower bound is on the outgoing divisors at positive depths. -/
theorem nativeCarry_increment_le_of_kinetic_history_comparison
    {D : AdaptedInfraredCutoffData} {g : ℂ} {A B C Q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hsmall : C / (1 - decay (1 / 4)) ≤ 1 / 2)
    (hdiv : ∀ j, 1 / 2 ≤ ‖nativeDivisor D g (j + 1)‖)
    (hquartic : ∀ j, ‖packet7C3ComplexQuartic D (j + 1) g -
      packet7C3ComplexQuartic D j g‖ ≤ Q * ‖g‖ * decay (1 / 2) ^ j)
    (hkinetic : ∀ j, ‖nativeDivisor D g (j + 2) - nativeDivisor D g (j + 1)‖ ≤
      A * ‖g‖ * decay (3 / 4) ^ j +
      B * (∑ k ∈ range (j + 1), decay (3 / 4) ^ (j - k) *
        ‖packet7C3ComplexQuartic D (k + 1) g - packet7C3ComplexQuartic D k g‖) +
      C * ∑ k ∈ range j, decay (3 / 4) ^ (j - k) *
        ‖nativeDivisor D g (k + 2) - nativeDivisor D g (k + 1)‖) :
    ∀ j, ‖nativeCarry D (j + 1) g - nativeCarry D j g‖ ≤
      8 * (A + B * Q / (1 - decay (1 / 4))) * ‖g‖ * decay (1 / 2) ^ j := by
  let r := decay (1 / 2)
  let s := decay (3 / 4)
  let M := A + B * Q / (1 - decay (1 / 4))
  let I := fun j => ‖nativeDivisor D g (j + 2) - nativeDivisor D g (j + 1)‖
  have hr : 0 < r := decay_pos _
  have hs : 0 ≤ s := (decay_pos _).le
  have hratio : s / r = decay (1 / 4) := by dsimp [s, r]; rw [decay_div]; norm_num
  have hgap : 0 < 1 - decay (1 / 4) := sub_pos.mpr (decay_lt_one (by norm_num))
  have hsr : s < r := (div_lt_one hr).mp (by rw [hratio]; linarith)
  have hM : 0 ≤ M := add_nonneg hA (div_nonneg (mul_nonneg hB hQ) hgap.le)
  have hinc : ∀ j, I j ≤ 2 * (M * ‖g‖) * r ^ j := by
    apply increments_le_of_recursion (mul_nonneg hM (norm_nonneg _)) hC hr hs hsr
      (by rwa [hratio])
    intro j
    have hboundary : A * ‖g‖ * s ^ j ≤ A * ‖g‖ * r ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr.le j) (by positivity)
    have hcost : (∑ k ∈ range (j + 1), s ^ (j - k) *
        ‖packet7C3ComplexQuartic D (k + 1) g - packet7C3ComplexQuartic D k g‖) ≤
        Q * ‖g‖ * (r ^ j / (1 - decay (1 / 4))) := by
      calc
        _ ≤ ∑ k ∈ range (j + 1), s ^ (j - k) * (Q * ‖g‖ * r ^ k) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hquartic k) (pow_nonneg hs _)
        _ = Q * ‖g‖ * ∑ k ∈ range (j + 1), s ^ (j - k) * r ^ k := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [← hratio]; exact geometric_convolution_le hr hs hsr j) (by positivity)
    calc
      I j ≤ _ := hkinetic j
      _ ≤ A * ‖g‖ * r ^ j + B * (Q * ‖g‖ * (r ^ j / (1 - decay (1 / 4)))) +
          C * ∑ k ∈ range j, s ^ (j - k) * I k :=
        add_le_add (add_le_add hboundary (mul_le_mul_of_nonneg_left hcost hB)) le_rfl
      _ = _ := by dsimp [M]; ring
  have hpos (j : ℕ) : 0 < ‖nativeDivisor D g (j + 1)‖ :=
    lt_of_lt_of_le (by norm_num) (hdiv j)
  have hne (j : ℕ) : nativeDivisor D g (j + 1) ≠ 0 := norm_pos_iff.mp (hpos j)
  intro j
  change ‖(nativeDivisor D g (j + 2))⁻¹ - (nativeDivisor D g (j + 1))⁻¹‖ ≤
    8 * M * ‖g‖ * r ^ j
  rw [inv_sub_inv (hne (j + 1)) (hne j), norm_div, norm_mul, norm_sub_rev]
  apply (div_le_iff₀ (mul_pos (hpos (j + 1)) (hpos j))).mpr
  calc
    I j ≤ 2 * (M * ‖g‖) * r ^ j := hinc j
    _ = (8 * M * ‖g‖ * r ^ j) * ((1 / 2) * (1 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hdiv (j + 1)) (hdiv j) (by norm_num) (norm_nonneg _))
      (by positivity [pow_nonneg hr.le j])

end TiltedIsing.Impl.Reference
