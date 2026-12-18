-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStepProjection

import TiltedIsing.Impl.RG.InfraredLocalizationTaylor
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Localization on the common projected sectors

§5.3 [`sec:first-integration`]. The source-relative first moment uses
distances to the source even when the two fields occupy the same site.
The sine replacement costs one higher power than quadratic subtraction.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem norm_momentum_sub_sine_le (q : ℝ × ℝ) :
    ‖q - Loc.sine.momentum q‖ ≤ ‖q‖ ^ 3 / 6 := by
  change ‖(q.1 - Real.sin q.1, q.2 - Real.sin q.2)‖ ≤ _
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  refine ⟨(Real.abs_sub_sin_le q.1).trans ?_, (Real.abs_sub_sin_le q.2).trans ?_⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_fst_le q) _
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_snd_le q) _

/-- Switching the actual quadratic projection from linear momentum to
sine momentum costs at most a cubic error times the norm of the slope. -/
theorem quadraticProjection_sineDefect
    (W : (ℝ × ℝ) → ℂ) (q : ℝ × ℝ) :
    ‖Loc.taylor.quadratic W q - Loc.sine.quadratic W q‖ ≤
      ‖fderiv ℝ W 0‖ * (‖q‖ ^ 3 / 6) := by
  have h : Loc.taylor.quadratic W q - Loc.sine.quadratic W q =
      fderiv ℝ W 0 (q - Loc.sine.momentum q) := by
    simp only [Loc.quadratic, Loc.momentum, map_sub]
    abel
  rw [h]
  exact ((fderiv ℝ W 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_momentum_sub_sine_le q) (norm_nonneg _))

/-- The source-anchored Fourier phase has first-order gain in the sum
of the distances from the source. The position of neither field is
silently fixed to the source. -/
theorem sourceBilinear_phase_gain (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (x : Fin 2 → ℤ × ℤ) {s : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖jetSymbolPhase α q x - 1‖ ≤
      s * (∑ i, momentumNorm (rgIntegerDisplacement (x i))) := by
  simp only [jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  refine (infraredPhase_sub_one_le _).trans ?_
  calc
    _ ≤ ∑ i, |jetLabelSign (α i) * momentumPairing (q i) (rgIntegerDisplacement (x i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, s * momentumNorm (rgIntegerDisplacement (x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hsign : |jetLabelSign (α i)| = 1 := by unfold jetLabelSign; split_ifs <;> norm_num
      rw [abs_mul, hsign, one_mul]
      exact (infraredMomentumDot_abs_le _ _).trans
        (mul_le_mul_of_nonneg_right (hq i) (momentumNorm_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Gain at the actual common (2,1) projection for a zero-jet
coefficient with an absolutely summable first moment around the source.
This estimate includes every allowed color order and the off-diagonal
flavor channels, for both projection tags. -/
theorem sourceBilinear_projection_gain (loc : Loc)
    (α : Fin 2 → Fin 4) (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    (K : (Fin 2 → ℤ × ℤ) → ℂ)
    (hK : Summable (fun x => ‖K x‖))
    (hM : Summable (fun x => ‖K x‖ * ∑ i, momentumNorm (rgIntegerDisplacement (x i))))
    (q : Fin 2 → ℝ × ℝ) {s : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ s) :
    let W (u : Fin 2 → ℝ × ℝ) := ∑' x, K x * jetSymbolPhase α u x
    ‖loc.remainder (n := 2) (m := 1) α W q‖ ≤
      s * ∑' x, ‖K x‖ * ∑ i, momentumNorm (rgIntegerDisplacement (x i)) := by
  intro W
  let f (x : Fin 2 → ℤ × ℤ) := K x * jetSymbolPhase α q x
  let b (x : Fin 2 → ℤ × ℤ) := ‖K x‖ * ∑ i, momentumNorm (rgIntegerDisplacement (x i))
  have hf : Summable f := by
    apply Summable.of_norm
    convert hK using 1
    funext x
    simp only [f, norm_mul, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hW₀ : W 0 = ∑' x, K x := by
    apply tsum_congr
    intro x
    simp [jetSymbolPhase, momentumPairing]
  have hbound (x : Fin 2 → ℤ × ℤ) : ‖f x - K x‖ ≤ s * b x := by
    rw [show f x - K x = K x * (jetSymbolPhase α q x - 1) by unfold f; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left (sourceBilinear_phase_gain α q x hq) (norm_nonneg _)).trans_eq
      (by unfold b; ring)
  have hB : Summable (fun x => s * b x) := hM.mul_left _
  have hn := hB.of_nonneg_of_le (fun x => norm_nonneg (f x - K x)) hbound
  rw [Loc.remainder, loc.project_source_bilinear α hα, hW₀]
  change ‖(∑' x, f x) - ∑' x, K x‖ ≤ _
  rw [← hf.tsum_sub hK.of_norm]
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hbound hB).trans_eq tsum_mul_left)

/-- The bilinear symbol relative to the source, with every retained
derivative multiplier in the complete ordered field word. -/
@[expose] noncomputable def sourceBilinearSymbol (α : Fin 2 → Fin 4)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ)
    (q : Fin 2 → ℝ × ℝ) : ℂ :=
  ∑ m : Fin 2 → JetMultiIndex,
    (∑' x, K m x * jetSymbolPhase α q x) * jetWordMultiplier α m q

/-- The actual projection retains the full zero-jet coefficient sum.
Positive-order words, including those supported at the source, do
not contribute to the localized coefficient. -/
theorem sourceBilinearSymbol_project_eq
    (loc : Loc) (α : Fin 2 → Fin 4) (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ) (q : Fin 2 → ℝ × ℝ) :
    loc.project 2 1 α (sourceBilinearSymbol α K) q =
      ∑' x, K (fun _ => JetMultiIndex.zero) x := by
  classical
  rw [loc.project_source_bilinear α hα]
  simp [sourceBilinearSymbol, jetWordMultiplier_at_zero, jetSymbolPhase, momentumPairing, mul_ite]

private theorem sourceBilinearSymbol_term_norm_le (α : Fin 2 → Fin 4)
    (K : (Fin 2 → ℤ × ℤ) → ℂ) (hK : Summable (fun x => ‖K x‖))
    (m : Fin 2 → JetMultiIndex) (q : Fin 2 → ℝ × ℝ) {s : ℝ}
    (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖(∑' x, K x * jetSymbolPhase α q x) * jetWordMultiplier α m q‖ ≤
      (∑' x, ‖K x‖) * s ^ (∑ i, (m i).order) := by
  have hφ (x : Fin 2 → ℤ × ℤ) : ‖K x * jetSymbolPhase α q x‖ = ‖K x‖ := by
    simp only [norm_mul, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hs : Summable (fun x => ‖K x * jetSymbolPhase α q x‖) := by simpa only [hφ] using hK
  have hsum := norm_tsum_le_tsum_norm hs
  simp only [hφ] at hsum
  have hmul : ‖jetWordMultiplier α m q‖ ≤ s ^ (∑ i, (m i).order) := by
    rw [jetWordMultiplier, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
    apply jetLegMultiplier_norm_le_of_coordinates
    intro a
    have hprod := (momentumProductNorm_le (q i)).trans (hq i)
    by_cases ha : a = 0
    · simpa only [jetMomentumCoordinate, ha, ite_true, ← Real.norm_eq_abs] using
        (norm_fst_le (q i)).trans hprod
    · simpa only [jetMomentumCoordinate, ha, ite_false, ← Real.norm_eq_abs] using
        (norm_snd_le (q i)).trans hprod
  rw [norm_mul]
  exact mul_le_mul hsum hmul (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)

/-- On the common source bilinear remainder, the zero-jet word pays
the first moment around the source. Each remaining word pays its own
derivative powers in the same engineering norm. -/
theorem sourceBilinearSymbol_remainder_norm_le
    (loc : Loc) (α : Fin 2 → Fin 4) (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ)
    (hK : ∀ m, Summable (fun x => ‖K m x‖))
    (hM : Summable (fun x => ‖K (fun _ => JetMultiIndex.zero) x‖ *
      ∑ i, momentumNorm (rgIntegerDisplacement (x i))))
    (q : Fin 2 → ℝ × ℝ) {s : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ s) :
    let z : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
    ‖loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α K) q‖ ≤
      s * (∑' x, ‖K z x‖ * ∑ i, momentumNorm (rgIntegerDisplacement (x i))) +
        ∑ m ∈ Finset.univ.erase z, (∑' x, ‖K m x‖) * s ^ (∑ i, (m i).order) := by
  classical
  intro z
  let W (u : Fin 2 → ℝ × ℝ) := ∑' x, K z x * jetSymbolPhase α u x
  let R (m : Fin 2 → JetMultiIndex) :=
    (∑' x, K m x * jetSymbolPhase α q x) * jetWordMultiplier α m q
  have hz : R z = W q := by simp [R, W, z, jetWordMultiplier]
  have hsplit : sourceBilinearSymbol α K q = W q + ∑ m ∈ Finset.univ.erase z, R m := by
    change (∑ m, R m) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hz]
  have hW₀ : W 0 = ∑' x, K z x := by simp [W, jetSymbolPhase, momentumPairing]
  have hL (u : Fin 2 → ℝ × ℝ) : loc.project 2 1 α W u = W 0 :=
    loc.project_source_bilinear α hα W u
  have hsmall := sourceBilinear_projection_gain loc α hα (K z) (hK z) hM q hq
  change ‖loc.remainder (n := 2) (m := 1) α W q‖ ≤ _ at hsmall
  rw [Loc.remainder, hL, hW₀] at hsmall
  rw [Loc.remainder, sourceBilinearSymbol_project_eq loc α hα, hsplit]
  change ‖W q + (∑ m ∈ Finset.univ.erase z, R m) - ∑' x, K z x‖ ≤ _
  rw [add_sub_right_comm]
  apply (norm_add_le _ _).trans
  apply add_le_add hsmall
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  exact sourceBilinearSymbol_term_norm_le α (K m) (hK m) m q hq

end TiltedIsing.Impl.RG.Packet3
