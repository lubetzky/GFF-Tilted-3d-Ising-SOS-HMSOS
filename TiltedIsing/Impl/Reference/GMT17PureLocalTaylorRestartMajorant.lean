-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A scale-independent quadratic budget for the Taylor restart

The linear irrelevant contraction and the quadratic connected bound
close with a single coupling radius. This is the scalar estimate used
in the induction, as in GMT20 §6.4.1 (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

/-- A strict linear restart contraction and a quadratic connected tail
preserve a quadratic irrelevant budget. The same coupling radius keeps
the total input below its convergence threshold at every restart. -/
theorem taylorRestart_quadratic_budget_of_tail {q A B E s : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hA : 0 < A) (hB : 0 < B) (hE : 0 ≤ E)
    (hs : 0 < s) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ t : ℝ, |t| < ε →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ D * t^2 →
        δ + A * |t| + E * t^2 ≤ s ∧
        q * δ + B * (δ + A * |t| + E * t^2)^2 ≤ D * t^2 := by
  let D := 4 * B * A^2 / (1 - q)
  have hD : 0 < D := div_pos (by positivity) (sub_pos.mpr hq1)
  refine ⟨min (A / (D + E)) (s / (2 * A)), D,
    lt_min (div_pos hA (by positivity)) (div_pos hs (by positivity)), hD, ?_⟩
  intro t ht δ hδ hδD
  have htA : (D + E) * |t| ≤ A := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (ht.le.trans (min_le_left _ _))
  have htS : 2 * A * |t| ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (ht.le.trans (min_le_right _ _))
  have hsq : |t|^2 = t^2 := sq_abs t
  have hdom : δ + A * |t| + E * t^2 ≤ 2 * A * |t| := by
    have h := mul_le_mul_of_nonneg_right htA (abs_nonneg t)
    rw [mul_assoc, ← pow_two, hsq] at h
    nlinarith only [hδD, h]
  have hinput : 0 ≤ δ + A * |t| + E * t^2 :=
    add_nonneg (add_nonneg hδ (mul_nonneg hA.le (abs_nonneg t))) (mul_nonneg hE (sq_nonneg t))
  have hbalance : (1 - q) * D = 4 * B * A^2 := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hq1.ne')]
  refine ⟨hdom.trans htS, ?_⟩
  calc
    _ ≤ q * (D * t^2) + B * (2 * A * |t|)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hδD hq)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinput hdom 2) hB.le)
    _ = D * t^2 := by
      rw [mul_pow, hsq, mul_pow]
      have h := congrArg (fun v : ℝ => v * t^2) hbalance
      nlinarith only [h]

/-- An inverse-square defect injected at every integration keeps its
root-scale inverse-square factor when the response constant is below
four. The final bound holds on every prefix of a torus with
\(L \ge M 2^J\). -/
theorem taylorDyadicDefect_le_of_step {q B : ℝ}
    (hq : 0 ≤ q) (hq4 : q < 4) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {L : ℝ}, 0 < L → ∀ (e : ℕ → ℝ) (J : ℕ),
      e 0 ≤ 0 →
      (∀ j < J, e (j + 1) ≤ q * e j + B * ((2 : ℝ)^(j+1) / L)^2) →
      ∀ j ≤ J, e j ≤ D * ((2 : ℝ)^j / L)^2 ∧
        ∀ {M : ℝ}, 0 < M → M * (2 : ℝ)^J ≤ L → e j ≤ D / M^2 := by
  let D := 4 * B / (4 - q)
  have hden : 0 < 4 - q := sub_pos.mpr hq4
  have hD : 0 ≤ D := div_nonneg (by positivity) hden.le
  have hbal : q * D + 4 * B = 4 * D := by
    have h : D * (4 - q) = 4 * B := div_mul_cancel₀ _ hden.ne'
    linarith only [h]
  refine ⟨D, hD, ?_⟩
  intro L hL e J hzero hstep
  have hmain (j : ℕ) (hj : j ≤ J) : e j ≤ D * ((2 : ℝ)^j / L)^2 := by
    induction j with
    | zero => exact hzero.trans (mul_nonneg hD (sq_nonneg _))
    | succ j ih =>
      have he : ((2 : ℝ)^(j+1) / L)^2 = 4 * ((2 : ℝ)^j / L)^2 := by
        rw [show (2 : ℝ)^(j+1) = (2 : ℝ)^j * 2 from pow_succ _ _]
        ring
      calc
        _ ≤ q * e j + B * ((2 : ℝ)^(j+1) / L)^2 := hstep j (Nat.lt_of_succ_le hj)
        _ ≤ q * (D * ((2 : ℝ)^j / L)^2) + B * ((2 : ℝ)^(j+1) / L)^2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hq) _
        _ = _ := by
          rw [he]
          have hh := congrArg (fun u : ℝ => u * ((2 : ℝ)^j / L)^2) hbal
          nlinarith only [hh]
  intro j hj
  refine ⟨hmain j hj, ?_⟩
  intro M hM hLM
  have hpow : (2 : ℝ)^j ≤ (2 : ℝ)^J := pow_le_pow_right₀ (by norm_num) hj
  have hquot : (2 : ℝ)^j / L ≤ M⁻¹ := by
    apply (div_le_iff₀ hL).mpr
    apply (le_inv_mul_iff₀ hM).mpr
    exact (mul_le_mul_of_nonneg_left hpow hM.le).trans hLM
  exact (hmain j hj).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot 2) hD).trans_eq
      (by rw [inv_pow, div_eq_mul_inv]))

end TiltedIsing.Impl.Reference.GMT20Parameters
