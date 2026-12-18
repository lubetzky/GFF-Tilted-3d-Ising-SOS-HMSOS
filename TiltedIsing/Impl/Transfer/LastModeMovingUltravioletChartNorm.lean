-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRelativeRows
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteGrouping
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import Mathlib.Tactic

/-! # Encoding the reflected ultraviolet estimate for the bare annulus -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- The weighted rows of a finite exterior support have finite norm at
every chart scale. The coefficients can be the summed ultraviolet
coefficients, as the bound on degree is independent of cumulant order. -/
theorem lastMode_ultravioletRelativeRows_finite
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) (κ ρ s : ℝ)
    {d : ℕ} (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → HexCoord ⧸ Γ)
    (c : Finset (Fin (2 * d)) → ℂ) :
    finiteVolumeJetRowNorm Γ
      (lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c)))
      κ ρ s < ⊤ := by
  unfold finiteVolumeJetRowNorm
  rw [tsum_eq_sum (s := Finset.range (2 * d))]
  · apply ENNReal.sum_lt_top.mpr
    intro k _
    simp only [tsum_fintype]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simp [Nat.factorial_pos])
        (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)))
  · intro k hk
    have hz (U : Finset (Fin (2 * d))) : U.card ≠ k + 2 := by
      have hU : U.card ≤ 2 * d := by simpa using U.card_le_univ
      have hk' : 2 * d ≤ k := Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h))
      omega
    simp only [lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows,
      lastMode_ultravioletGroupedSiteRows, dite_eq_right (hz _), Finset.sum_const_zero,
      mul_zero, zero_div, norm_zero, ENNReal.ofReal_zero, tsum_zero]

/-- The weighted row difference is exactly the chart distance between the
actual ultraviolet exterior projection and the twisted bulk input. Both
sides use the same field weight and scale, including at the physical
outer scale (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletChartNorm_sub_periodized
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (p : Fin 2 → ℝ × ℝ)
    (τ : Fin 2 → AddChar HexCoord ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {d : ℕ} (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → HexCoord ⧸ Γ)
    (c : Finset (Fin (2 * d)) → ℂ) (V : JetKernel p) (hV : V.FiniteAt κ ρ s) :
    let rows := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c))
    let hfin := lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x c
    let U := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ n α j z, ‖phase n α j z‖ = 1,
    let B := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let proj := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
    ENNReal.ofReal ‖proj U - B‖ =
      finiteVolumeJetRowNorm Γ (fun n α z =>
        finiteVolumeBBFAlternatingRow Γ τ (rows n) α z -
          V.periodizedRelativeRow Γ (n + 1) α (phase n α) z) κ ρ s := by
  intro rows hfin U phase hphase B proj
  have hU : finiteVolumeJetChartDecode Γ κ ρ s (proj U) =
      fun n => finiteVolumeBBFAlternatingRow Γ τ (rows n) := by
    dsimp only [proj]
    rw [witnessGridChartAlternating_decode,
      show finiteVolumeJetChartDecode Γ κ ρ s U = rows from
        finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs rows hfin]
  have hB : finiteVolumeJetChartDecode Γ κ ρ s B =
      fun n α => V.periodizedRelativeRow Γ (n + 1) α (phase n α) :=
    (V.periodizedChart_norm_le Γ phase hphase κ ρ s hκ hρ hs hV).1
  rw [← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs (proj U - B)]
  congr 1
  funext n α z
  have hsub : finiteVolumeJetChartDecode Γ κ ρ s (proj U - B) n α z =
      finiteVolumeJetChartDecode Γ κ ρ s (proj U) n α z -
        finiteVolumeJetChartDecode Γ κ ρ s B n α z := by
    simp only [finiteVolumeJetChartDecode, lp.coeFn_sub, Pi.sub_apply, sub_div]
  rw [hsub, hU, hB]

end TiltedIsing.Impl.Transfer
