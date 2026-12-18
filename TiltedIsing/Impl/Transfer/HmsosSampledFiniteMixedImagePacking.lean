-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.Elementary
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform packing with the absolute image excess -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The winding excess can be made uniformly small against the
dyadic marked mass. Late shells use the dyadic weight, and the
finitely many early shells use the common lower bound on the
initial scale. The size cutoff is independent of the member and
the shell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_imageExcess_mul_dyadicWeight_le_of_size
    (a b C ϑ s₀ δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hϑ : 0 < ϑ)
    (hs₀ : 0 < s₀) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ (D : InfraredShellData), s₀ ≤ D.dStar.val →
      ∀ (N : ℝ), N₀ ≤ N → ∀ j : ℕ,
      dyadicWeight ϑ j * (1 + C * Real.exp (-a * Real.sqrt (b * N * infraredScale D j))) ≤ 1 + δ := by
  have hLog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRate : 0 < ϑ * Real.log 2 := mul_pos hϑ hLog
  obtain ⟨J, hJ⟩ := exists_nat_ge (Real.log (1 + C) / (ϑ * Real.log 2))
  let s₁ := s₀ / (2 : ℝ) ^ J
  have hs₁ : 0 < s₁ := div_pos hs₀ (pow_pos zero_lt_two _)
  let u := max 0 (Real.log (C / δ) / a)
  have hu : 0 ≤ u := le_max_left _ _
  let R := u ^ 2 / (b * s₁)
  let N₀ := max 1 R
  have hN₀ : 0 < N₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨N₀, hN₀, ?_⟩
  intro D hStar N hN j
  let s := infraredScale D j
  let x := Real.exp (-a * Real.sqrt (b * N * s))
  have hx : x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.sqrt_nonneg _))
  have hjOne : dyadicWeight ϑ j ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hϑ.le (Nat.cast_nonneg _)) hLog.le))
  have hjNonneg : 0 ≤ dyadicWeight ϑ j := Real.exp_nonneg _
  by_cases hj : J ≤ j
  · have hFactor : 1 + C * x ≤ 1 + C * 1 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hx hC.le) 1
    have hArg : Real.log (1 + C) ≤ ϑ * (j : ℝ) * Real.log 2 := by
      have h := (div_le_iff₀ hRate).mp (hJ.trans (Nat.cast_le.mpr hj))
      exact h.trans_eq (by ring)
    have hProd : dyadicWeight ϑ j * (1 + C) ≤ 1 := by
      have hPos : 0 < 1 + C := by linarith
      rw [← Real.exp_log hPos, show dyadicWeight ϑ j =
        Real.exp (-(ϑ * (j : ℝ) * Real.log 2)) from rfl, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith only [hArg])
    calc
      _ ≤ dyadicWeight ϑ j * (1 + C) :=
        mul_le_mul_of_nonneg_left (hFactor.trans_eq (by rw [mul_one])) hjNonneg
      _ ≤ 1 := hProd
      _ ≤ _ := le_add_of_nonneg_right hδ.le
  · have hs : s₁ ≤ s := by
      have hPow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J :=
        pow_le_pow_right₀ one_le_two (le_of_lt (Nat.lt_of_not_ge hj))
      exact (div_le_div_of_nonneg_left hs₀.le (pow_pos zero_lt_two _) hPow).trans
        (div_le_div_of_nonneg_right hStar (pow_nonneg zero_le_two _))
    have hNu : u ^ 2 ≤ b * N * s := by
      have hR : R ≤ N := (le_max_right 1 R).trans hN
      have hS := mul_le_mul_of_nonneg_left hs (mul_nonneg hb.le (hN₀.trans_le hN).le)
      calc
        _ ≤ N * (b * s₁) := (div_le_iff₀ (mul_pos hb hs₁)).mp hR
        _ = b * N * s₁ := by ring
        _ ≤ _ := hS
    have hRoot : u ≤ Real.sqrt (b * N * s) := by
      rw [← Real.sqrt_sq hu]
      exact Real.sqrt_le_sqrt hNu
    have he : Real.log (C / δ) ≤ a * Real.sqrt (b * N * s) :=
      ((div_le_iff₀ ha).mp (le_max_right 0 (Real.log (C / δ) / a))).trans
        ((mul_comm u a).le.trans (mul_le_mul_of_nonneg_left hRoot ha.le))
    have hExp : x ≤ δ / C := by
      rw [← Real.exp_log (div_pos hδ hC)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_div hδ.ne' hC.ne']
      rw [Real.log_div hC.ne' hδ.ne'] at he
      linarith only [he]
    have hMass : C * x ≤ δ := (mul_comm C x).le.trans ((le_div_iff₀ hC).mp hExp)
    calc
      _ ≤ dyadicWeight ϑ j * (1 + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hMass 1) hjNonneg
      _ ≤ _ := mul_le_of_le_one_left (by linarith) hjOne

end TiltedIsing.Impl.Transfer

end
