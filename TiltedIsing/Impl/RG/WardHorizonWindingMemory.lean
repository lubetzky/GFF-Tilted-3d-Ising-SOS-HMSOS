-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardHorizonForcing
import TiltedIsing.Impl.RG.ReferencePlanarStoppingMemory
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The winding defects sum through the moving horizon even with a
uniform amplification at each shell. A small total forcing pays the
activity margin used to invoke each step. -/
theorem wardHorizon_difference_le_of_amplifiedWindingStep
    (β a lo : ℝ) (hβ : 0 ≤ β) (ha : 0 < a) (hlo : 0 < lo) :
    ∃ C > 0, ∀ (L A B : ℝ) (N : ℕ) (Δ : ℕ → ℝ≥0∞) (margin : ℝ≥0∞),
      let x (j : ℕ) := L / (2 : ℝ)^j
      lo ≤ x N → 0 ≤ A → 0 ≤ B →
      ENNReal.ofReal ((A+B)*C) ≤ margin →
      Δ 0 ≤ ENNReal.ofReal (B * Real.exp (-a * Real.sqrt (x 0))) →
      (∀ j < N, Δ j ≤ margin →
        Δ (j+1) ≤ ENNReal.ofReal β * Δ j +
          ENNReal.ofReal (A * Real.exp (-a * Real.sqrt (x (j+1))))) →
      ∀ j ≤ N, Δ j ≤ ENNReal.ofReal ((A+B)*C * Real.exp (-(a/2) * Real.sqrt (x j))) := by
  obtain ⟨C, hC, hMemory⟩ := referencePlanar_p115_stoppingMemory_of_recurrence β a lo hβ ha hlo
  refine ⟨C, hC, ?_⟩
  intro L A B N Δ margin x hVolume hA hB hMargin hSeed hStep
  have hL : 0 ≤ L := by
    have hPos : 0 < L / (2 : ℝ)^N := hlo.trans_le hVolume
    have hp := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mp hPos
    simpa only [zero_mul] using hp.le
  have hAt (j : ℕ) (hj : j ≤ N) : lo ≤ x j := by
    exact hVolume.trans (div_le_div_of_nonneg_left hL (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj))
  have hScale (j k : ℕ) (hk : k ≤ j) : x (j-k) = 2^k * x j := by
    dsimp only [x]
    rw [show (2 : ℝ)^j = 2^(j-k)*2^k by rw [← pow_add, Nat.sub_add_cancel hk]]
    field_simp
  have hStay (j : ℕ) :
      ENNReal.ofReal ((A+B)*C * Real.exp (-(a/2) * Real.sqrt (x j))) ≤ margin := by
    apply le_trans _ hMargin
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)))
      (by positivity) |>.trans_eq (mul_one _))
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let E (k : ℕ) := Δ (j-k)
    have hFirst : E j ≤ ENNReal.ofReal (B * Real.exp (-a * Real.sqrt (2^j*x j))) := by
      rw [← hScale j j le_rfl, Nat.sub_self]
      simpa only [E, Nat.sub_self] using hSeed
    have hRec (k : ℕ) (hk : k < j) :
        E k ≤ ENNReal.ofReal β * E (k+1) +
          ENNReal.ofReal (A * Real.exp (-a * Real.sqrt (2^k*x j))) := by
      have hpred : j-(k+1) < j := by omega
      have hGuard := (ih _ hpred (hpred.le.trans hj)).trans (hStay _)
      have he : j-(k+1)+1 = j-k := by omega
      simpa only [E, he, hScale j k hk.le] using hStep _ (hpred.trans_le hj) hGuard
    simpa only [E, Nat.sub_zero] using hMemory (x j) A B (hAt j hj) hA hB j E hFirst hRec

end TiltedIsing.Impl.RG.Weak51.WardMerger
