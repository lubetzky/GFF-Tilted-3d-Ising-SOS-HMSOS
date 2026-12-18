-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedBranchDepthSum
import Mathlib.Tactic

/-! # Reserving both paths with a one-eighth source input -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The forced suffix preserves both path prices when the input source
already spends its one-eighth reserve. The ordinary change arrives at
the seven-eighths rate, leaving enough reserve at their meeting. -/
theorem marked_forced_recursion_le_of_sourcePath_and_changePath
    (t h j : ℕ) (hj : max t h ≤ j) (x : ℕ → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hInit : x (max t h) ≤ B * decay (1/8)^(max t h-t) * decay (5/8)^(max t h-h))
    (hStep : ∀ k, max t h ≤ k → k < j →
      x (k+1) ≤ decay (7/8) * x k + C * decay (1/8)^(k-t) * decay (7/8)^(k-h)) :
    x j ≤ (B + C / (decay (1/8)*decay (5/8)*(1-decay (1/8)))) *
      decay (1/8)^(j-t) * decay (5/8)^(j-h) := by
  let q := decay (1/8)
  let u := decay (5/8)
  let r := decay (7/8)
  have hq : 0 < q := decay_pos _
  have hu : 0 < u := decay_pos _
  have hq₁ : q < 1 := decay_lt_one (by norm_num)
  have hr : 0 < r := decay_pos _
  have hProduct : r = q * u * q := by
    simp only [q, u, r, decay, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    norm_num
  have hru : r ≤ u := by
    unfold r u decay
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  let K := B + C / (q*u*(1-q))
  have hDen : 0 < q*u*(1-q) := by positivity
  have hBK : B ≤ K := le_add_of_nonneg_right (div_nonneg hC hDen.le)
  have hK : 0 ≤ K := hB.trans hBK
  have hClose : r * K + C ≤ K * q * u := by
    rw [hProduct]
    have heq : C / (q*u*(1-q)) * (q*u*(1-q)) = C := div_mul_cancel₀ _ hDen.ne'
    calc
      q * u * q * K + C ≤ q * u * q * K + K * (q*u*(1-q)) := by
        gcongr
        rw [← heq]
        apply mul_le_mul_of_nonneg_right _ hDen.le
        exact le_add_of_nonneg_left hB
      _ = K * q * u := by ring
  have hAll (k : ℕ) (hk : max t h ≤ k) (hk' : k ≤ j) :
      x k ≤ K * q^(k-t) * u^(k-h) := by
    induction k, hk using Nat.le_induction with
    | base =>
      exact hInit.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBK (pow_nonneg hq.le _)) (pow_nonneg hu.le _))
    | succ k hk ih =>
      have hkt : t ≤ k := (le_max_left ..).trans hk
      have hkh : h ≤ k := (le_max_right ..).trans hk
      have hSS : x (k+1) ≤ (r * K + C) * q^(k-t) * u^(k-h) := by
        calc
          _ ≤ r * x k + C * q^(k-t) * r^(k-h) := hStep k hk (by omega)
          _ ≤ r * (K * q^(k-t) * u^(k-h)) + C * q^(k-t) * u^(k-h) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) hr.le) ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hru _)
              (mul_nonneg hC (pow_nonneg hq.le _))
          _ = _ := by ring
      have ht' : k+1-t = k-t+1 := by omega
      have hh' : k+1-h = k-h+1 := by omega
      rw [ht', hh', pow_succ, pow_succ]
      calc
        _ ≤ (K * q * u) * q^(k-t) * u^(k-h) := hSS.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClose (pow_nonneg hq.le _))
            (pow_nonneg hu.le _))
        _ = _ := by ring
  exact hAll j hj le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
