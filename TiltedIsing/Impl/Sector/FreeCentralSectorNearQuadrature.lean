-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorCellLogLower

import TiltedIsing.Impl.Dimers.TorusPressureLogRegularity
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Data.Finset.CastCard

/-! # The near-node contribution to free deleted quadrature -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set
open scoped Classical

noncomputable section

/-- The angular free symbol has Lipschitz constant bounded by the sum of its two weights. -/
theorem freeSectorDispersion_lipschitz (ρ : OpenDensitySimplex) (k p : ℝ × ℝ) :
    ‖freeDispersion (freeWeights ρ) k - freeDispersion (freeWeights ρ) p‖ ≤
      (freeWeights ρ 1 + freeWeights ρ 2) * ‖k - p‖ := by
  let w := Transfer.densityLiquidWeights ρ
  have hₐ := w.a_pos
  have hb : w.a * freeWeights ρ 1 = w.b := by
    change (Transfer.densitySineWeight ρ 0 / Transfer.densitySineMaximum ρ) *
      (Transfer.densitySineWeight ρ 1 / Transfer.densitySineWeight ρ 0) =
      Transfer.densitySineWeight ρ 1 / Transfer.densitySineMaximum ρ
    field_simp [(Transfer.densitySineWeight_pos ρ 0).ne']
  have hc : w.a * freeWeights ρ 2 = w.c := by
    change (Transfer.densitySineWeight ρ 0 / Transfer.densitySineMaximum ρ) *
      (Transfer.densitySineWeight ρ 2 / Transfer.densitySineWeight ρ 0) =
      Transfer.densitySineWeight ρ 2 / Transfer.densitySineMaximum ρ
    field_simp [(Transfer.densitySineWeight_pos ρ 0).ne']
  apply le_of_mul_le_mul_left _ hₐ
  rw [← mul_assoc, mul_add, hb, hc, ← abs_of_pos hₐ, ← Real.norm_eq_abs, ← Complex.norm_real,
    ← norm_mul, mul_sub]
  rw [← Transfer.densityLiquid_symbol, ← Transfer.densityLiquid_symbol]
  exact Dimers.kasteleynSymbol_norm_sub_le w k p

/-- Every retained grid point has a nonzero free symbol. -/
theorem freeSectorDeletedGridSymbol_ne_zero {T : RGTorusShape} {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) {ρ : OpenDensitySimplex} {θ z : Circle × Circle}
    (hz : z ∈ freeSectorDeletedCharacterGrid T ρ θ) :
    freeSectorGridSymbol ρ z ≠ 0 := by
  let k := freeSectorPrincipalAngles z
  have hk : freeSectorMomentumPoint k = z := freeSectorMomentumPoint_principalAngles z
  have hkm : k ∈ momentumSquare := by
    obtain ⟨h₁, h₂⟩ := freeSectorPrincipalAngles_mem z
    exact ⟨⟨h₁.1.le, h₁.2⟩, ⟨h₂.1.le, h₂.2⟩⟩
  rw [← hk] at hz ⊢
  rw [freeSectorGridSymbol_momentumPoint]
  intro he
  rcases (Transfer.freeDispersion_zero_iff ρ k hkm).mp he with hp | hp
  · have hb := freeSectorDeletedCharacterGrid_norm_lower hshape hz true
    rw [hp] at hb
    simp only [ite_true, sub_self, norm_zero] at hb
    exact (not_le_of_gt (by positivity : 0 < Real.pi / (2 * max 1 H * (T.scale : ℝ)))) hb
  · have hb := freeSectorDeletedCharacterGrid_norm_lower hshape hz false
    rw [hp] at hb
    simp only [Bool.false_eq_true, ite_false, sub_self, norm_zero] at hb
    exact (not_le_of_gt (by positivity : 0 < Real.pi / (2 * max 1 H * (T.scale : ℝ)))) hb

private theorem freeSectorNearLogSymbol_upper (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ (θ z : Circle × Circle),
      z ∈ freeSectorNearGrid T ρ θ H → z ∈ freeSectorDeletedCharacterGrid T ρ θ →
        freeSectorLogSymbol ρ z ≤ -Real.log (T.scale : ℝ) + C := by
  by_cases he : K.Nonempty
  · have ht := (Transfer.continuous_freeWeights 1).add (Transfer.continuous_freeWeights 2)
    obtain ⟨ρ₀, _, hmax⟩ := hK.exists_isMaxOn he ht.continuousOn
    let B := freeWeights ρ₀ 1 + freeWeights ρ₀ 2
    let R := 4 * max 1 H * Real.pi
    have hB : 0 < B := add_pos (Transfer.freeWeights_positive ρ₀ _) (Transfer.freeWeights_positive ρ₀ _)
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨|Real.log (B * R)|, abs_nonneg _, ?_⟩
    intro T hshape ρ hρ θ z hz hd
    obtain ⟨_, positive, k, hk, hkd⟩ := Finset.mem_filter.mp hz
    let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
    have h0 : freeDispersion (freeWeights ρ) p = 0 := by
      cases positive
      · exact (Transfer.freeDispersion_prescribed_zeros ρ).2
      · exact (Transfer.freeDispersion_prescribed_zeros ρ).1
    have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hp : ‖freeSectorGridSymbol ρ z‖ ≤ B * R / (T.scale : ℝ) := by
      rw [← hk, freeSectorGridSymbol_momentumPoint]
      calc
        _ = ‖freeDispersion (freeWeights ρ) k - freeDispersion (freeWeights ρ) p‖ := by rw [h0, sub_zero]
        _ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * ‖k - p‖ := freeSectorDispersion_lipschitz _ _ _
        _ ≤ B * (R / (T.scale : ℝ)) :=
          mul_le_mul (hmax hρ) hkd (norm_nonneg _) hB.le
        _ = _ := (mul_div_assoc B R _).symm
    dsimp only [freeSectorLogSymbol]
    refine (Real.log_le_log (norm_pos_iff.mpr (freeSectorDeletedGridSymbol_ne_zero hshape hd)) hp).trans ?_
    rw [Real.log_div (mul_pos hB hR).ne' hn.ne']
    linarith [le_abs_self (Real.log (B * R))]
  · exact ⟨0, le_rfl, fun _ _ ρ hρ => (he ⟨ρ, hρ⟩).elim⟩

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. On the bounded union of near cells,
each retained center contributes at most (-\log N + O(1)), and each cell
average contributes at least (-\log N - O(1)). The two erased centers
account for the resulting (2\log N) difference. -/
theorem freeSectorDeletedQuadrature_near : FreeSectorDeletedNearQuadratureStatement := by
  intro K hK H
  obtain ⟨M, hM⟩ := freeSectorNearGrid_card_le H
  obtain ⟨C₁, hC₁, hpoint⟩ := freeSectorNearLogSymbol_upper K hK H
  obtain ⟨C₂, hC₂, N₁, hmean⟩ := freeSectorCellLogMean_lower_near K hK H
  obtain ⟨N₂, hdistinct⟩ := freeSectorSelectedGridMode_ne K hK H
  refine ⟨(M : ℝ) * (C₁ + C₂), max N₁ N₂, ?_⟩
  intro T hN hshape ρ hρ θ
  let U := freeSectorNearGrid T ρ θ H
  let D := freeSectorDeletedCharacterGrid T ρ θ
  let n := Real.log (T.scale : ℝ)
  let z₁ := freeSectorSelectedGridMode T ρ θ true
  let z₂ := freeSectorSelectedGridMode T ρ θ false
  have h₁ : z₁ ∈ U := freeSectorSelectedGridMode_mem_near hshape ρ θ true
  have h₂ : z₂ ∈ U := freeSectorSelectedGridMode_mem_near hshape ρ θ false
  have hn : z₂ ≠ z₁ := (hdistinct T ((le_max_right _ _).trans hN) hshape ρ hρ θ).symm
  have hG : U ⊆ freeSectorCharacterGrid T θ := Finset.filter_subset _ _
  have hUD : U ∩ D = (U.erase z₁).erase z₂ := by
    change U ∩ ((freeSectorCharacterGrid T θ).erase z₁ |>.erase z₂) = _
    rw [Finset.inter_erase, Finset.inter_erase, Finset.inter_eq_left.mpr hG]
  have hcard : ((U ∩ D).card : ℝ) = (U.card : ℝ) - 2 := by
    rw [hUD, Finset.cast_card_erase_of_mem (Finset.mem_erase.mpr ⟨hn, h₂⟩),
      Finset.cast_card_erase_of_mem h₁]
    ring
  have h_sumPoint : (∑ z ∈ U ∩ D, freeSectorLogSymbol ρ z) ≤ ((U ∩ D).card : ℝ) * (-n + C₁) := by
    have h := Finset.sum_le_sum (s := U ∩ D) fun z hz =>
      hpoint T hshape ρ hρ θ z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have h_sumMean : (U.card : ℝ) * (-n - C₂) ≤ ∑ z ∈ U, freeSectorCellLogMean T ρ z := by
    have h := Finset.sum_le_sum (s := U) fun z hz =>
      hmean T ((le_max_left _ _).trans hN) hshape ρ hρ θ z hz
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have hMu : (U.card : ℝ) ≤ M := by exact_mod_cast hM T hshape ρ θ
  change (∑ z ∈ U ∩ D, freeSectorLogSymbol ρ z) -
      (∑ z ∈ U, freeSectorCellLogMean T ρ z) ≤ 2 * n + (M : ℝ) * (C₁ + C₂)
  calc
    _ ≤ ((U ∩ D).card : ℝ) * (-n + C₁) - U.card * (-n - C₂) := sub_le_sub h_sumPoint h_sumMean
    _ = 2 * n + U.card * (C₁ + C₂) - 2 * C₁ := by rw [hcard]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hMu (add_nonneg hC₁ hC₂)]

/-- The compact-uniform far-cell estimate is the only remaining field of
the deleted-product upper bound. -/
theorem freeSectorDeletedGridUpperStatement_of_farQuadrature
    (hfar : FreeSectorDeletedFarQuadratureStatement) :
    FreeSectorDeletedGridUpperStatement :=
  freeSectorDeletedGridUpperStatement_of_quadrature ⟨freeSectorDeletedQuadrature_near, hfar⟩

end

end TiltedIsing.Impl.RG

end
