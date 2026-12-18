-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
import Mathlib.Tactic

/-! # Colour cancellation in the moving ultraviolet chart weight -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The inverse representatives and orthonormal Fourier factors cancel
in every colour-balanced ultraviolet word. A common representative
scale contributes its inverse once per retained occurrence (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletWordScale_norm
    {T : RGTorusShape} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d)))
    (hbal : (U.filter (fun j => (out j).2 = true)).card =
      (U.filter (fun j => (out j).2 = false)).card) :
    let Γ := torusFirstStepModePeriodLattice T
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let scale j := if (out j).2 then volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    (∏ i, ‖scale (U.orderEmbOfFin rfl i)‖) = |c|⁻¹ ^ U.card := by
  intro Γ volume nsite fourier rB rW scale
  let B := volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
  let W := volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
  have hv : volume = nsite := by
    exact congrArg (fun n : ℕ => (n : ℂ))
      (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hn : nsite ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfourier : fourier ≠ 0 := by
    change (Real.sqrt (Fintype.card (HexCoord ⧸ Γ) : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hd : 0 < Real.sqrt cut.cutoff.d.1 := Real.sqrt_pos_of_pos cut.cutoff.d.2
  have hBW : B * W = torusFirstStepModeGauge y * ((c : ℂ)⁻¹ * (c : ℂ)⁻¹) := by
    dsimp only [B, W]
    rw [hv]
    have hBWreal : (rB : ℂ) * (rW : ℂ) = (c : ℂ) * (c : ℂ) := by
      have h : rB * rW = c * c := by
        dsimp only [rB, rW]
        field_simp [hd.ne']
      exact_mod_cast h
    calc
      _ = (nsite * nsite⁻¹) * (fourier * fourier⁻¹) * (nsite⁻¹ * nsite) *
          (torusFirstStepModeGauge y * ((rB : ℂ)⁻¹ * (rW : ℂ)⁻¹)) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ hn, mul_inv_cancel₀ hfourier, inv_mul_cancel₀ hn,
          one_mul, one_mul, one_mul, ← mul_inv, hBWreal, mul_inv]
  have hnorm : ‖B‖ * ‖W‖ = |c|⁻¹ * |c|⁻¹ := by
    rw [← norm_mul, hBW]
    have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
      unfold torusFirstStepModeGauge
      simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, hg, one_mul]
  let e := (U.orderEmbOfFin rfl).toEmbedding
  have he : Finset.univ.map e = U := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change j ∈ Set.range (U.orderEmbOfFin rfl) ↔ j ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  change (∏ i, ‖scale (e i)‖) = _
  rw [← Finset.prod_map Finset.univ e (fun j => ‖scale j‖), he]
  let black j := (out j).2 = true
  have hb (j) : ¬ black j ↔ (out j).2 = false := by
    cases hj : (out j).2 <;> simp [black, hj]
  have hsplit : (U.filter black).card + (U.filter (fun j => (out j).2 = false)).card = U.card := by
    simp only [← hb]
    exact Finset.card_filter_add_card_filter_not _
  rw [← Finset.prod_filter_mul_prod_filter_not U black]
  have hblack : (∏ j ∈ U.filter black, ‖scale j‖) = ‖B‖ ^ (U.filter black).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun j hj => by
      have h : (out j).2 = true := (Finset.mem_filter.mp hj).2
      simp [scale, h, B])
  have hwhite : (∏ j ∈ U.filter (fun j => ¬ black j), ‖scale j‖) =
      ‖W‖ ^ (U.filter (fun j => (out j).2 = false)).card := by
    simp only [hb]
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun j hj => by
      have h : (out j).2 = false := (Finset.mem_filter.mp hj).2
      simp [scale, h, W])
  change (U.filter black).card = (U.filter (fun j => (out j).2 = false)).card at hbal
  rw [hblack, hwhite, ← hbal, ← mul_pow, hnorm, mul_pow, ← pow_add]
  have hcard : (U.filter black).card + (U.filter black).card = U.card :=
    (congrArg (fun k => (U.filter black).card + k) hbal).trans hsplit
  rw [hcard]

end TiltedIsing.Impl.Transfer
