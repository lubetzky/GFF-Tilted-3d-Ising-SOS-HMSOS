-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra
import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellMass
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
import Mathlib.Tactic

/-! # An integrable fixed-cutoff envelope for the transported band

For the finite-order volume limit, the C.3 band is the sum of
canonical shells and one real-dilated upper shell. The estimate is
uniform on the centered cell, with the finite ultraviolet scale
retained in the prefactor.
-/

public section

namespace TiltedIsing.Impl.Reference

/-- Each transported band is bounded on the centered cell by one
stretched-exponential envelope. The amplitude is proportional to
`2^M`, and the rate is independent of the upper dilation and period. -/
theorem nativeUVC3TopSpatialBand_cellDecay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (h M : ℕ), h ≤ M →
      ∀ (ω : Bool) (x : ℝ × ℝ), ‖x‖ ≤ L/2 →
        ‖nativeUVC3TopSpatialBand L hL t h M ω x‖ ≤
          C * (2 : ℝ)^M * Real.exp (-a * Real.sqrt ‖x‖) := by
  obtain ⟨C, a, hC, ha, H⟩ := nativeUVC3FiniteShell_decay 1 zero_lt_one
  obtain ⟨C₀, a₀, hC₀, ha₀, H₀⟩ := nativeUVC3TopShell_decay false
  obtain ⟨C₁, a₁, hC₁, ha₁, H₁⟩ := nativeUVC3TopShell_decay true
  let b := min a (min a₀ a₁)
  have hb : 0 < b := lt_min ha (lt_min ha₀ ha₁)
  refine ⟨2*C+C₀+C₁, b, by positivity, hb, ?_⟩
  intro L hL hside t h M hh ω x hx
  let e := Real.exp (-b * Real.sqrt ‖x‖)
  have hgain (d : ℝ) (hd : b ≤ d) (k : ℕ) :
      Real.exp (-d * Real.sqrt ((2 : ℝ)^k * ‖x‖)) ≤ e := by
    apply Real.exp_le_exp.mpr
    have hxk : ‖x‖ ≤ (2 : ℝ)^k * ‖x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
    calc
      _ ≤ -b * Real.sqrt ((2 : ℝ)^k * ‖x‖) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hd) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hxk) (neg_nonpos.mpr hb.le)
  have hshell (k : ℕ) (hk : k ≤ M) :
      ‖nativeUVC3FiniteShellKernel L hL M k ω x‖ ≤ C * (2 : ℝ)^k * e := by
    have hLk : 1 ≤ L * (2 : ℝ)^k :=
      one_le_mul_of_one_le_of_one_le hside (one_le_pow₀ (by norm_num))
    have Hk := H L hL M (k : ℤ) ω x (by exact_mod_cast hk) (by simpa only [zpow_natCast] using hLk) hx
    rw [zpow_natCast] at Hk
    exact Hk.trans (mul_le_mul_of_nonneg_left (hgain a (min_le_left _ _) k) (by positivity))
  have hband (n : ℕ) (hn : n ≤ M) :
      ‖nativeUVC3SpatialBand L hL (M-n : ℕ) M ω x‖ ≤
        C * ((2 : ℝ)^(M+1) - (2 : ℝ)^((M-n)+1)) * e := by
    induction n with
    | zero => simp [nativeUVC3SpatialBand, nativeUVC3BandMultiplier]
    | succ n ih =>
      let k := M-n
      have hk : k ≤ M := Nat.sub_le _ _
      have hpred : ((M-(n+1) : ℕ) : ℤ) = (k : ℤ)-1 := by dsimp [k]; omega
      have hpow : (M-(n+1))+1 = k := by dsimp [k]; omega
      rw [hpred, hpow, nativeUVC3SpatialBand_step]
      refine (norm_add_le _ _).trans ((add_le_add (ih (by omega)) (hshell k hk)).trans_eq ?_)
      change C*((2 : ℝ)^(M+1)-(2 : ℝ)^(k+1))*e + C*(2 : ℝ)^k*e = _
      rw [pow_succ (2 : ℝ) k]
      ring
  have hcanonical := hband (M-h) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hh] at hcanonical
  have hcanonical' : ‖nativeUVC3SpatialBand L hL h M ω x‖ ≤
      (2*C) * (2 : ℝ)^M * e := by
    refine hcanonical.trans (mul_le_mul_of_nonneg_right ?_ (by unfold e; positivity))
    rw [pow_succ (2 : ℝ) M]
    nlinarith only [mul_nonneg hC.le (show 0 ≤ (2 : ℝ)^(h+1) by positivity)]
  have hpart : ‖nativeUVC3TopShellKernel L hL t M ω x‖ ≤ (C₀+C₁) * (2 : ℝ)^M * e := by
    cases ω
    · refine (H₀ L hL t M x hside hx).trans ((mul_le_mul_of_nonneg_left
        (hgain a₀ ((min_le_right _ _).trans (min_le_left _ _)) M) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₁.le) (by positivity)) (by unfold e; positivity)
    · refine (H₁ L hL t M x hside hx).trans ((mul_le_mul_of_nonneg_left
        (hgain a₁ ((min_le_right _ _).trans (min_le_right _ _)) M) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC₀.le) (by positivity)) (by unfold e; positivity)
  rw [nativeUVC3TopSpatialBand_eq_add L hL t h M (by exact_mod_cast hh)]
  exact (norm_add_le _ _).trans ((add_le_add hcanonical' hpart).trans_eq (by ring))

end TiltedIsing.Impl.Reference
