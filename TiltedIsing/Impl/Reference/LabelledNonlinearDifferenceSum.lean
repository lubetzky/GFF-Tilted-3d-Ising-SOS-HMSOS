-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledHistoryDifferenceMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # Summation of ordered tuples with a single changed coefficient -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem marked_geometric_le (n : ℕ) :
    ((n+2 : ℕ) : ℝ≥0∞) * (1/2)^n ≤ 2 * (3/4)^n := by
  have h (n : ℕ) : ((n : ℝ)+2) * (1/2)^n ≤ 2 * (3/4)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, pow_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hle : ((n : ℝ)+1+2)*(1/2) ≤ ((n : ℝ)+2)*(3/4) := by linarith
      calc
        _ = (((n : ℝ)+1+2)*(1/2))*(1/2)^n := by ring
        _ ≤ (((n : ℝ)+2)*(3/4))*(1/2)^n :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (((n : ℝ)+2)*(1/2)^n)*(3/4) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 3/4)
  have h12 : ENNReal.ofReal (1/2 : ℝ) = 1/2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h34 : ENNReal.ofReal (3/4 : ℝ) = 3/4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hcast : (↑(n+2 : ℕ) : ℝ) = (n : ℝ)+2 := by norm_num
  have hL : ENNReal.ofReal (((n : ℝ)+2)*(1/2)^n) =
      ((n+2 : ℕ) : ℝ≥0∞) * (1/2)^n := by
    rw [← hcast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2), h12]
  have hR : ENNReal.ofReal (2*(3/4)^n) = (2 : ℝ≥0∞)*(3/4)^n := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4), h34]
    norm_num
  simpa only [hL, hR] using ENNReal.ofReal_le_ofReal (h n)

/-- The nonlinear ordered-tuple envelope with one signed input difference
is summable on the same small-input ball as the quadratic envelope.
There is one factor of the difference mass and one factor of the common
input mass. The arity factor for choosing the changed slot is included. -/
theorem labelledNonlinearDifference_sum_le_of_envelope
    {I : Type*} (e Δ : I → ℝ≥0∞) (θ : ℝ≥0∞)
    (hsmall : θ * (∑' i, e i) ≤ 1/2)
    (M : (n : ℕ) → (Fin (n+2) → I) → ℝ≥0∞)
    (hM : ∀ n p, M n p ≤
      θ^(n+1) * ∑ i : Fin (n+2), ∏ j : Fin (n+2), if j = i then Δ (p j) else e (p j)) :
    (∑' n, ∑' p, M n p) ≤ 8 * θ * (∑' i, e i) * (∑' i, Δ i) := by
  classical
  let U := ∑' i, e i
  let V := ∑' i, Δ i
  have hrow (n : ℕ) (i : Fin (n+2)) :
      (∑' p : Fin (n+2) → I, ∏ j : Fin (n+2), if j = i then Δ (p j) else e (p j)) =
        V * U^(n+1) := by
    let W (j : Fin (n+2)) := if j = i then Δ else e
    have hW (p : Fin (n+2) → I) (j : Fin (n+2)) :
        W j (p j) = if j = i then Δ (p j) else e (p j) := by by_cases hj : j = i <;> simp [W,hj]
    simp_rw [← hW]
    rw [tsum_pi_product, Fin.prod_univ_succAbove _ i]
    simp only [W, ite_true, i.succAbove_ne, ite_false, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, U, V]
  have horder (n : ℕ) :
      (∑' p, M n p) ≤ (θ * U * V) * (2 * (3/4)^n) := by
    refine (ENNReal.tsum_le_tsum (hM n)).trans ?_
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ = (θ * U * V) * (((n+2 : ℕ) : ℝ≥0∞) * (θ*U)^n) := by
        rw [pow_succ θ, pow_succ U, mul_pow]
        ac_rfl
      _ ≤ (θ * U * V) * (((n+2 : ℕ) : ℝ≥0∞) * (1/2)^n) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' hsmall _))
      _ ≤ _ := mul_le_mul' le_rfl (marked_geometric_le n)
  refine (ENNReal.tsum_le_tsum horder).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hn : (1 - 3/4 : ℝ≥0∞)⁻¹ = 4 := by
    have h34 : ENNReal.ofReal (3/4 : ℝ) = 3/4 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    rw [← h34, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hn]
  norm_num [U, V, mul_assoc, mul_left_comm, mul_comm]

end TiltedIsing.Impl.Reference.Packet7R1
