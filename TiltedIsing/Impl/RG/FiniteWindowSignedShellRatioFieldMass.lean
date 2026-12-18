-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import Mathlib.Tactic

/-! # Weighted ordinary word cost of changing field division -/

public section

open scoped ENNReal
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem norm_scaled_pow_sub_one_le (r : ℂ) (hr : ‖r‖ ≤ 3) (n : ℕ) :
    ‖(r * (1 / 4 : ℂ)) ^ n - (1 / 4 : ℂ) ^ n‖ ≤ ‖r - 1‖ := by
  let a : ℂ := r * (1 / 4)
  let b : ℂ := 1 / 4
  change ‖a ^ n - b ^ n‖ ≤ _
  have hb : ‖b‖ = 1 / 4 := by norm_num [b, norm_div]
  have ha : ‖a‖ ≤ 3 / 4 := by
    change ‖r * b‖ ≤ _
    rw [norm_mul, hb]
    linarith
  have hab : ‖a - b‖ = ‖r - 1‖ / 4 := by
    rw [show a - b = (r - 1) * b by dsimp only [a]; ring, norm_mul, hb]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) =
      (a ^ n - b ^ n) * a + b ^ n * (a - b) by simp only [pow_succ]; ring]
    have hbn : ‖b ^ n‖ ≤ 1 := by
      rw [norm_pow, hb]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ ‖a ^ n - b ^ n‖ * ‖a‖ + ‖b ^ n‖ * ‖a - b‖ := by
        simpa only [norm_mul] using
          norm_add_le ((a ^ n - b ^ n) * a) (b ^ n * (a - b))
      _ ≤ ‖r - 1‖ * (3 / 4) + 1 * (‖r - 1‖ / 4) := by
        rw [hab]
        gcongr
      _ = ‖r - 1‖ := by ring

/-- A change of field division of an extensive prepared word retains its
pinned kernel and costs at most the ratio difference at half the field weight.
The estimate is uniform in the exterior degree and the period. -/
theorem StagedTerm.ordinaryMass_fieldChange_le {w : Window} (H κ : ℝ)
    (j : ℕ) (r : ℂ) (hr : ‖r‖ ≤ 3) (t : StagedTerm w) :
    let t' := t.scale (r ^ (t.f / 2) - 1)
    ‖t'.coeff‖ₑ * stagedOrdinaryMass w (H / 2) κ j t'.dirs t'.kernel ≤
      ‖r - 1‖ₑ * (‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel) := by
  obtain ⟨d, hd⟩ := t.even_f
  have hfd : t.f / 2 = d := by omega
  have hdegree : ((H / 2) * Real.sqrt (stagedScale j)) ^ t.f =
      (1 / 4 : ℝ) ^ d * (H * Real.sqrt (stagedScale j)) ^ t.f := by
    rw [hd, ← two_mul, pow_mul, pow_mul]
    rw [show (H / 2 * Real.sqrt (stagedScale j)) ^ 2 =
      (1 / 4 : ℝ) * (H * Real.sqrt (stagedScale j)) ^ 2 by ring, mul_pow]
  have hp : ‖r ^ d - 1‖ * (1 / 4 : ℝ) ^ d ≤ ‖r - 1‖ := by
    have hquarter : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num [norm_div]
    rw [← hquarter, ← norm_pow, ← norm_mul, sub_mul, one_mul, ← mul_pow]
    exact norm_scaled_pow_sub_one_le r hr d
  dsimp only [StagedTerm.scale]
  rw [hfd, stagedOrdinaryMass, stagedOrdinaryMass, hdegree, mul_assoc ((1 / 4 : ℝ) ^ d),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 4 : ℝ) ^ d), enorm_mul]
  calc
    _ = ENNReal.ofReal (‖r ^ d - 1‖ * (1 / 4 : ℝ) ^ d) *
        (‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
          (stagedScale j) ^ ordinaryJetOrder t.dirs) *
          ENNReal.ofReal (((stagedScale j) ^ 2)⁻¹) *
          stagedAnchoredVariation w κ (stagedScale j) (stagedScale_pos j) t.kernel)) := by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      ring
    _ ≤ _ := by
      rw [← ofReal_norm (r - 1)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hp) le_rfl

/-- The weighted ordinary presentation infimum controls the field-division
difference at half the field weight, with one factor of the ratio change. -/
theorem stagedOrdinaryNuExt_fieldChange_le (w : Window) (H κ : ℝ)
    (j : ℕ) (r : ℂ) (hr : ‖r‖ ≤ 3) (X : PreparedCoords w) :
    stagedOrdinaryNuExt w (H / 2) κ j (stagedFieldDivision w r X - X) ≤
      ‖r - 1‖ₑ * stagedOrdinaryNuExt w H κ j X := by
  by_cases hrone : r = 1
  · subst r
    have hzero : stagedFieldDivision w 1 X - X = 0 := by
      funext S
      simp [stagedFieldDivision_apply]
    rw [hzero, sub_self, enorm_zero, zero_mul]
    exact stagedOrdinaryNuExt_le w (H / 2) κ j [] (by simp [stagedOrdinaryListValue])
  have hrzero : ‖r - 1‖ₑ ≠ 0 := by simpa using sub_ne_zero.mpr hrone
  conv_rhs => unfold stagedOrdinaryNuExt
  rw [ENNReal.mul_iInf_of_ne hrzero enorm_ne_top]
  refine le_iInf fun l => ?_
  rw [ENNReal.mul_iInf_of_ne hrzero enorm_ne_top]
  refine le_iInf fun hl => ?_
  let changeField (t : StagedTerm w) := t.scale (r ^ (t.f / 2) - 1)
  refine (stagedOrdinaryNuExt_le w (H / 2) κ j (l.map changeField) ?_).trans ?_
  · rw [← hl]
    clear hl X
    have hterm (t : StagedTerm w) :
        (changeField t).ordinaryValue = stagedFieldDivision w r t.ordinaryValue -
          t.ordinaryValue := by
      funext S
      rw [Pi.sub_apply, stagedFieldDivision_apply]
      by_cases h : S.card = t.f
      · simp only [changeField, StagedTerm.scale, StagedTerm.ordinaryValue, h]
        ring
      · simp only [changeField, StagedTerm.scale, StagedTerm.ordinaryValue,
          finiteWindowTransferWord_coord_eq_zero_of_card_ne _ _ _ _ _ _ h,
          mul_zero, sub_zero]
    induction l with
    | nil => simp [stagedOrdinaryListValue]
    | cons t l ih =>
      simp only [List.map_cons, stagedOrdinaryListValue, List.sum_cons] at ih ⊢
      rw [hterm, ih, map_add]
      abel
  · clear hl
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (t.ordinaryMass_fieldChange_le H κ j r hr) ih

/-- On the ratio half-disc, the old prepared interaction pays the
change in its field division through the difference of the incoming ratios. -/
theorem stagedOrdinaryNuExt_fieldChange_atRatio_le (w : Window) (H κ : ℝ)
    (j : ℕ) (z y : ℂ) (hz : ‖z‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) (X : PreparedCoords w) :
    stagedOrdinaryNuExt w (H / 2) κ j
      (stagedFieldDivision w ((1+z)⁻¹ * (1+y)) X - X) ≤
      ENNReal.ofReal (2 * ‖z - y‖) * stagedOrdinaryNuExt w H κ j X := by
  have hzLower : 1 / 2 ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hzInv : ‖(1 + z)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) hzLower).trans (by norm_num)
  have hyUpper : ‖1 + y‖ ≤ 3 / 2 := by
    have h := norm_add_le (1 : ℂ) y
    rw [norm_one] at h
    linarith
  have hr : ‖(1 + z)⁻¹ * (1 + y)‖ ≤ 3 := by
    rw [norm_mul]
    exact (mul_le_mul hzInv hyUpper (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hzNe : 1 + z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hzLower)
  have hDiff : (1 + z)⁻¹ * (1 + y) - 1 = (1 + z)⁻¹ * (y - z) := by
    rw [show y - z = (1 + y) - (1 + z) by ring, mul_sub, inv_mul_cancel₀ hzNe]
  have hCost : ‖(1 + z)⁻¹ * (1 + y) - 1‖ₑ ≤ ENNReal.ofReal (2 * ‖z - y‖) := by
    rw [← ofReal_norm, hDiff, norm_mul, norm_sub_rev y z]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hzInv (norm_nonneg _))
  exact (stagedOrdinaryNuExt_fieldChange_le w H κ j _ hr X).trans
    (mul_le_mul' hCost le_rfl)

/-- Finiteness of the ordinary presentation cost enforces parity and
scalar normalization for the prepared input at any prescribed ratio. -/
theorem preparedTame_of_stagedOrdinaryNuExt_lt_top (w : Window) (H κ : ℝ)
    (j : ℕ) (X : PreparedCoords w) (hX : stagedOrdinaryNuExt w H κ j X < ⊤) :
    X ∈ PreparedTame w := by
  unfold stagedOrdinaryNuExt at hX
  simp only [iInf_lt_iff] at hX
  obtain ⟨l, hl, hMass⟩ := hX
  rw [← hl]
  intro S hS
  clear hl X hMass
  have hterm (t : StagedTerm w) : t.ordinaryValue S = 0 := by
    have h : S.card ≠ t.f := by
      rcases hS with rfl | hS
      · simpa using (Nat.ne_of_lt (lt_of_lt_of_le (by decide : 0 < 2) t.two_le))
      · intro h
        rw [h] at hS
        exact hS t.even_f
    rw [StagedTerm.ordinaryValue, finiteWindowTransferWord_coord_eq_zero_of_card_ne
      _ _ _ _ _ _ h, mul_zero]
  induction l with
  | nil => rfl
  | cons t l ih =>
    simpa only [stagedOrdinaryListValue, List.map_cons, List.sum_cons, Pi.add_apply,
      hterm, zero_add] using ih

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
