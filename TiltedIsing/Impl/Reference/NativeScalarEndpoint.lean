-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCarryIncrement
public import TiltedIsing.Impl.Reference.PrescribedScalarAdjacent
import Mathlib.Tactic

/-! # Boundary terms in the signed adjacent ordinary scalar comparison -/

public section

open Finset

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The two native endpoint errors and the first quartic and ratio
changes give the boundary forcing in the adjacent kinetic recurrence.
The remaining ratio changes carry one fewer shell of memory. -/
theorem nativeDivisor_adjacent_le_of_scalarEndpoint_and_pureComparison
    (q z S : ℕ → ℂ) (F B C Q₀ Z₀ x : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq₀ : ‖q 0‖ ≤ Q₀*x) (hz₀ : ‖z 1 - z 0‖ ≤ Z₀*x) :
    let σ := decay (3/4)
    (∀ j, ‖z (j+1) - S j‖ ≤ F*x*σ^j) →
    (∀ j, ‖S (j+1) - S j‖ ≤
      B*(σ^(j+1)*‖q 0‖ + ∑ k ∈ range (j+1), σ^(j-k)*‖q (k+1) - q k‖) +
      C*(σ^j*‖z 1 - z 0‖ + ∑ k ∈ range j, σ^(j-1-k)*‖z (k+2) - z (k+1)‖)) →
    ∀ j, ‖(1 + z (j+2)) - (1 + z (j+1))‖ ≤
      (F*(1+σ) + B*σ*Q₀ + C*Z₀)*x*σ^j +
      B*(∑ k ∈ range (j+1), σ^(j-k)*‖q (k+1) - q k‖) +
      (C/σ)*∑ k ∈ range j, σ^(j-k)*‖(1 + z (k+2)) - (1 + z (k+1))‖ := by
  intro σ hEnd hPure j
  have hσ : 0 < σ := decay_pos _
  have hTail :
      C * (∑ k ∈ range j, σ^(j-1-k)*‖z (k+2) - z (k+1)‖) =
        (C/σ) * ∑ k ∈ range j, σ^(j-k)*‖(1 + z (k+2)) - (1 + z (k+1))‖ := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [show j-k = (j-1-k)+1 by omega, pow_succ, add_sub_add_left_eq_sub]
    field_simp
  rw [add_sub_add_left_eq_sub]
  calc
    _ = ‖((z (j+2) - S (j+1)) + (S (j+1) - S j)) - (z (j+1) - S j)‖ := by
      congr 1
      abel
    _ ≤ (‖z (j+2) - S (j+1)‖ + ‖S (j+1) - S j‖) + ‖z (j+1) - S j‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (hEnd (j+1)) (hPure j)) (hEnd j)
    _ ≤ _ := by
      have hq := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hq₀ (pow_nonneg hσ.le (j+1))) hB
      have hz := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz₀ (pow_nonneg hσ.le j)) hC
      rw [mul_add B, mul_add C, hTail, pow_succ σ j] at *
      linarith only [hq, hz]

end TiltedIsing.Impl.Reference.Packet7R1
