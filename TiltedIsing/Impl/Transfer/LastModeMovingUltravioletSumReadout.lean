-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows

/-! # Summing the moving ultraviolet coefficients in the chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Decode the sum of ultraviolet cumulant charts directly from the
sum of the signed physical support coefficients. This preserves
the translating-origin average and the relative-leg gauge at all
degrees (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletChartDecode_tsum_of_supportCoefficients
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    {d : ℕ} (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → Q[Γ])
    (c : ℕ → Finset (Fin (2 * d)) → ℂ) (U : ℕ → FiniteVolumeJetChart Γ)
    (hc : ∀ S, Summable (fun j => c j S)) (hU : Summable U)
    (hdecode : ∀ j, finiteVolumeJetChartDecode Γ κ ρ s (U j) =
      lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x (c j)))) :
    finiteVolumeJetChartDecode Γ κ ρ s (∑' j, U j) =
      lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x (fun S => ∑' j, c j S))) := by
  funext n α z
  let i : FiniteVolumeJetIndex Γ := ⟨n, α, z⟩
  let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 i
  let den : ℂ := finiteVolumeJetChartWeight Γ κ ρ s i
  have htsum : finiteVolumeJetChartDecode Γ κ ρ s (∑' j, U j) n α z =
      ∑' j, finiteVolumeJetChartDecode Γ κ ρ s (U j) n α z := by
    change ev (∑' j, U j) / den = ∑' j, ev (U j) / den
    simp only [ev.map_tsum hU, div_eq_mul_inv, tsum_mul_right]
  rw [htsum]
  simp only [hdecode, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, div_eq_mul_inv,
    tsum_mul_right, tsum_mul_left]
  apply congrArg (· * (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (z j))⁻¹)
  apply congrArg (((n + 2).factorial : ℂ) * ·)
  apply congrArg ((Fintype.card Q[Γ] : ℂ)⁻¹ * ·)
  refine (Summable.tsum_finsetSum ?_).trans ?_
  · intro t _
    unfold lastMode_ultravioletGroupedSiteRows
    refine summable_sum fun S _ => ?_
    split_ifs with h
    · exact summable_sum fun w _ => by split_ifs <;> simp [hc]
    · exact summable_zero
  · apply Finset.sum_congr rfl
    intro t _
    unfold lastMode_ultravioletGroupedSiteRows
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro S _
      split_ifs with h
      · rw [Summable.tsum_finsetSum]
        · apply Finset.sum_congr rfl
          intro w _
          split_ifs <;> simp
        · intro w _
          split_ifs <;> simp [hc]
      · simp
    · intro S _
      split_ifs with h
      · exact summable_sum fun w _ => by split_ifs <;> simp [hc]
      · exact summable_zero

end TiltedIsing.Impl.Transfer
