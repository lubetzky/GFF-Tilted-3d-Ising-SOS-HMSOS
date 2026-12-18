-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.Elementary
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingHistory
import Mathlib.Tactic

/-! # Accumulated finite-size marks on the sampled dyadic shells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- A fixed polynomial in the number of levels uses only the quarter-power
between the bulk and finite-source estimates. The constant depends on the
polynomial degree, with the same exponential winding weight at the root
(the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_polynomial_reserve (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
      ((j : ℝ) + 1) ^ p * dyadicWeight (3 / 4) j ≤ K * dyadicWeight (1 / 2) j := by
  let a := Real.log 2 / 4
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let f (n : ℕ) := (n : ℝ) ^ p * Real.exp (-a * (n : ℝ))
  have hf : Summable f := Real.summable_pow_mul_exp_neg_nat_mul p ha
  have hf₀ (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  let K := Real.exp a * max 1 (∑' n, f n)
  refine ⟨K, mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro j
  have h := (hf.le_tsum (j + 1) (fun n _ => hf₀ n)).trans (le_max_right (1 : ℝ) _)
  have hw : dyadicWeight (3 / 4) j =
      (Real.exp a * Real.exp (-a * ((j : ℝ) + 1))) * dyadicWeight (1 / 2) j := by
    simp only [dyadicWeight, ← Real.exp_add]
    congr 1
    dsimp only [a]
    ring
  calc
    _ = Real.exp a * f (j + 1) * dyadicWeight (1 / 2) j := by
      rw [hw]
      simp only [f, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) (Real.exp_pos _).le

/-- The sum of injected shell errors absorbs relevance amplification at
all earlier shells. An injection with the bulk three-quarter power retains
that power in the accumulated error, and any fixed polynomial count of
marked levels can then be paid from the quarter-power reserve. The constant
precedes the volume-scale product and the stopping level (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
Here `R` is `N * s₀`, and `e j` is the positive mass of the marked row. -/
theorem hmsosSampledShell_halfPower_of_markedRecurrence
    (a b c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R B : ℝ) (e : ℕ → ℝ), 0 ≤ B →
      e 0 ≤ B * dyadicSourceTerm (3 / 4) c R 0 →
      ∀ j, 0 ≤ e j →
      (∀ k < j, e (k + 1) ≤ Real.exp (b * Real.log 2) * e k +
        B * dyadicSourceTerm (3 / 4) c R (k + 1)) →
      a ≤ dyadicScale j * R →
        ((j : ℝ) + 1) ^ p * e j ≤ (B * C) * dyadicSourceTerm (1 / 2) c' R j := by
  obtain ⟨K, hK, hpoly⟩ := hmsosSampledShell_polynomial_reserve p
  obtain ⟨L, hrec⟩ := finiteVolumeWinding_prefix_le_of_step a (b + 3 / 4) c c' ha hc' hcc'
  refine ⟨max 1 L * K, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hK, ?_⟩
  intro R B e hB hzero j hej hstep hj
  let x (k : ℕ) := dyadicScale k * R
  let w (k : ℕ) := Real.exp (((3 / 4 : ℝ) * (k : ℝ)) * Real.log 2)
  let f (k : ℕ) := w k * e k
  have hx (k : ℕ) : x (k + 1) * Real.exp (Real.log 2) = x k := by
    change (dyadicScale (k + 1) * R) * Real.exp (Real.log 2) = dyadicScale k * R
    rw [mul_right_comm]
    congr 1
    simp only [dyadicScale, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
    congr 1
    ring
  have hw (k : ℕ) : w k * dyadicWeight (3 / 4) k = 1 := by
    simp only [w, dyadicWeight, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hf₀ : f 0 ≤ B * Real.exp (-c * Real.sqrt (x 0)) := by
    simpa [f, w, x, dyadicSourceTerm, dyadicWeight] using hzero
  have hstep' (k : ℕ) (hk : k < j) : f (k + 1) ≤ Real.exp ((b + 3 / 4) * Real.log 2) * f k +
      B * Real.exp (-c * Real.sqrt (x (k + 1))) := by
    have hamp : w (k + 1) * Real.exp (b * Real.log 2) =
        Real.exp ((b + 3 / 4) * Real.log 2) * w k := by
      simp only [w, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
      congr 1
      ring
    have hinj : w (k + 1) * (B * dyadicSourceTerm (3 / 4) c R (k + 1)) =
        B * Real.exp (-c * Real.sqrt (x (k + 1))) := by
      unfold dyadicSourceTerm x
      calc
        _ = B * ((w (k + 1) * dyadicWeight (3 / 4) (k + 1)) *
            Real.exp (-c * Real.sqrt (dyadicScale (k + 1) * R))) := by ring
        _ = _ := by rw [hw, one_mul]
    calc
      _ ≤ w (k + 1) * (Real.exp (b * Real.log 2) * e k +
          B * dyadicSourceTerm (3 / 4) c R (k + 1)) :=
        mul_le_mul_of_nonneg_left (hstep k hk) (Real.exp_pos _).le
      _ = _ := by
        change _ = Real.exp ((b + 3 / 4) * Real.log 2) * (w k * e k) + _
        rw [mul_add, hinj, ← mul_assoc, hamp, mul_assoc]
  have hfj : 0 ≤ f j := mul_nonneg (Real.exp_pos _).le hej
  have hf := hrec x f B hB j hfj (fun k _ => hx k) hf₀ hstep' hj
  have he : e j ≤ (B * max 1 L) * dyadicSourceTerm (3 / 4) c' R j := by
    have h := mul_le_mul_of_nonneg_right hf (Real.exp_pos
      (-(((3 / 4 : ℝ) * (j : ℝ)) * Real.log 2))).le
    have hleft : f j * dyadicWeight (3 / 4) j = e j := by
      change (w j * e j) * dyadicWeight (3 / 4) j = e j
      rw [mul_right_comm, hw, one_mul]
    change f j * dyadicWeight (3 / 4) j ≤ _ at h
    rw [hleft] at h
    calc
      _ ≤ (B * L * Real.exp (-c' * Real.sqrt (x j))) * dyadicWeight (3 / 4) j := h
      _ = B * L * dyadicSourceTerm (3 / 4) c' R j := by
        unfold dyadicSourceTerm x
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) L) hB) (by
          unfold dyadicSourceTerm dyadicWeight
          positivity)
  calc
    _ ≤ ((j : ℝ) + 1) ^ p * ((B * max 1 L) * dyadicSourceTerm (3 / 4) c' R j) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((j : ℝ) + 1) ^ p * dyadicWeight (3 / 4) j *
        ((B * max 1 L) * Real.exp (-c' * Real.sqrt (dyadicScale j * R))) := by
      unfold dyadicSourceTerm
      ring
    _ ≤ (K * dyadicWeight (1 / 2) j) *
        ((B * max 1 L) * Real.exp (-c' * Real.sqrt (dyadicScale j * R))) :=
      mul_le_mul_of_nonneg_right (hpoly j)
        (mul_nonneg (mul_nonneg hB (zero_le_one.trans (le_max_left _ _))) (Real.exp_pos _).le)
    _ = _ := by unfold dyadicSourceTerm; ring

/-- A fixed polynomial in the source order and a fixed polynomial in the
number of scales can be paid simultaneously. The first enlarges the base of
the exponential coefficient bound, while the second uses the quarter-power
scale reserve. Both constants are fixed before the order, scale and volume
(the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_halfPower_sourceOrder_of_markedRecurrence
    (a b c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R B : ℝ) (e : ℕ → ℕ → ℝ), 0 ≤ B →
      ∀ m j : ℕ, 0 ≤ e m j →
      e m 0 ≤ B ^ m * dyadicSourceTerm (3 / 4) c R 0 →
      (∀ k < j, e m (k + 1) ≤ Real.exp (b * Real.log 2) * e m k +
        B ^ m * dyadicSourceTerm (3 / 4) c R (k + 1)) →
      a ≤ dyadicScale j * R →
        ((m : ℝ) + 1) ^ q * (((j : ℝ) + 1) ^ p * e m j) ≤
          (((2 : ℝ) ^ q * B) ^ m * C) * dyadicSourceTerm (1 / 2) c' R j := by
  obtain ⟨C, hC, hrec⟩ := hmsosSampledShell_halfPower_of_markedRecurrence a b c c' ha hc' hcc' p
  refine ⟨C, hC, ?_⟩
  have order_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, show 0 ≤ (m : ℝ) by positivity]
  intro R B e hB m j hej hzero hstep hj
  have hp : ((m : ℝ) + 1) ^ q ≤ ((2 : ℝ) ^ q) ^ m := by
    rw [← pow_mul, Nat.mul_comm q m, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (order_le_two_pow m) _
  have h := hrec R (B ^ m) (e m) (pow_nonneg hB m) hzero j hej hstep hj
  have hn : 0 ≤ (B ^ m * C) * dyadicSourceTerm (1 / 2) c' R j := by
    unfold dyadicSourceTerm dyadicWeight
    positivity
  calc
    _ ≤ ((m : ℝ) + 1) ^ q * ((B ^ m * C) * dyadicSourceTerm (1 / 2) c' R j) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ((2 : ℝ) ^ q) ^ m * ((B ^ m * C) * dyadicSourceTerm (1 / 2) c' R j) :=
      mul_le_mul_of_nonneg_right hp hn
    _ = _ := by rw [mul_pow]; ring

end TiltedIsing.Impl.Transfer

end
