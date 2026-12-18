-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import Mathlib.Tactic

/-! # Ordinary cost of a varied shell preparation -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Concatenating ordinary presentations gives the triangle inequality also
when a coordinate vector has no finite-cost presentation. -/
theorem stagedOrdinaryNuExt_add_le (w : Window) (H κ : ℝ) (j : ℕ)
    (X Y : PreparedCoords w) :
    stagedOrdinaryNuExt w H κ j (X + Y) ≤
      stagedOrdinaryNuExt w H κ j X + stagedOrdinaryNuExt w H κ j Y := by
  conv_rhs => unfold stagedOrdinaryNuExt
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun l => le_iInf fun hl => le_iInf fun r => le_iInf fun hr => ?_
  refine (stagedOrdinaryNuExt_le w H κ j (r ++ l) ?_).trans_eq ?_
  · simpa only [stagedOrdinaryListValue, List.map_append, List.sum_append] using
      congrArg₂ (· + ·) hr hl
  · simp only [List.map_append, List.sum_append]

/-- Field division maps an ordinary presentation at weight `H` to one at
`H / 2` when the multiplier per leg pair has norm at most four. -/
theorem stagedOrdinaryNuExt_fieldDivision_le (w : Window) (H κ : ℝ) (j : ℕ)
    (r : ℂ) (hr : ‖r‖ ≤ 4) (X : PreparedCoords w) :
    stagedOrdinaryNuExt w (H / 2) κ j (stagedFieldDivision w r X) ≤
      stagedOrdinaryNuExt w H κ j X := by
  conv_rhs => unfold stagedOrdinaryNuExt
  refine le_iInf fun l => le_iInf fun hl => ?_
  let rescale (t : StagedTerm w) := t.scale (r ^ (t.f / 2))
  refine (stagedOrdinaryNuExt_le w (H / 2) κ j (l.map rescale) ?_).trans ?_
  · rw [← hl]
    clear hl X
    have hterm (t : StagedTerm w) :
        (rescale t).ordinaryValue = stagedFieldDivision w r t.ordinaryValue := by
      funext S
      rw [stagedFieldDivision_apply]
      by_cases h : S.card = t.f
      · simp only [rescale, StagedTerm.scale, StagedTerm.ordinaryValue, h]
        ring
      · simp only [rescale, StagedTerm.scale, StagedTerm.ordinaryValue,
          TwoRun.finiteWindowTransferWord_coord_eq_zero_of_card_ne _ _ _ _ _ _ h, mul_zero]
    induction l with
    | nil => simp [stagedOrdinaryListValue]
    | cons t l ih =>
      simp only [List.map_cons, stagedOrdinaryListValue, List.sum_cons] at ih ⊢
      rw [hterm, ih, map_add]
  · clear hl X
    have hterm (t : StagedTerm w) :
        ‖(rescale t).coeff‖ₑ * stagedOrdinaryMass w (H / 2) κ j t.dirs t.kernel ≤
          ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel := by
      obtain ⟨d, hd⟩ := t.even_f
      have hfd : t.f / 2 = d := by omega
      have hdegree : ((H / 2) * Real.sqrt (stagedScale j)) ^ t.f =
          (1 / 4 : ℝ) ^ d * (H * Real.sqrt (stagedScale j)) ^ t.f := by
        rw [hd, ← two_mul, pow_mul, pow_mul]
        rw [show (H / 2 * Real.sqrt (stagedScale j)) ^ 2 =
          (1 / 4 : ℝ) * (H * Real.sqrt (stagedScale j)) ^ 2 by ring, mul_pow]
      have hCoeff : ‖r ^ d‖ₑ * ENNReal.ofReal ((1 / 4 : ℝ) ^ d) ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_pow, ← mul_pow]
        refine ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by positivity) ?_)
        linarith
      have hFourth : 0 ≤ (1 / 4 : ℝ) ^ d := by positivity
      simp only [rescale, StagedTerm.scale, hfd, enorm_mul, stagedOrdinaryMass, hdegree,
        mul_assoc ((1 / 4 : ℝ) ^ d), ENNReal.ofReal_mul hFourth]
      calc
        _ = (‖r ^ d‖ₑ * ENNReal.ofReal ((1 / 4 : ℝ) ^ d)) *
            (‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
              (stagedScale j) ^ ordinaryJetOrder t.dirs) *
              ENNReal.ofReal (((stagedScale j) ^ 2)⁻¹) *
              stagedAnchoredVariation w κ (stagedScale j) (stagedScale_pos j) t.kernel)) := by
          ring
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul' hCoeff (le_refl _)
    induction l with
    | nil => simp
    | cons t l ih =>
      simpa only [List.map_cons, List.sum_cons, rescale, StagedTerm.scale] using
        add_le_add (hterm t) ih

private theorem stagedOrdinaryListValue_scale {w : Window} (z : ℂ) (l : List (StagedTerm w)) :
    stagedOrdinaryListValue (l.map (StagedTerm.scale z)) = z • stagedOrdinaryListValue l := by
  have hv (t : StagedTerm w) : (t.scale z).ordinaryValue = z • t.ordinaryValue := by
    funext S
    simp only [StagedTerm.scale, StagedTerm.ordinaryValue, Pi.smul_apply, smul_eq_mul, mul_assoc]
  induction l with
  | nil => simp [stagedOrdinaryListValue]
  | cons t l ih =>
    simp only [stagedOrdinaryListValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [hv, smul_add, ← ih]

/-- Scaling every ordinary term scales the presentation cost by the scalar norm. -/
theorem stagedOrdinaryNuExt_smul_le (w : Window) (H κ : ℝ) (j : ℕ) (z : ℂ)
    (hz : z ≠ 0) (a : PreparedCoords w) :
    stagedOrdinaryNuExt w H κ j (z • a) ≤ ‖z‖ₑ * stagedOrdinaryNuExt w H κ j a := by
  have h0 : ‖z‖ₑ ≠ 0 := by simpa using hz
  have ht : ‖z‖ₑ ≠ ⊤ := enorm_ne_top
  conv_rhs => unfold stagedOrdinaryNuExt
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine le_iInf fun l => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine le_iInf fun hl => ?_
  refine (stagedOrdinaryNuExt_le w H κ j (l.map (StagedTerm.scale z)) ?_).trans_eq ?_
  · rw [stagedOrdinaryListValue_scale, hl]
  · clear hl
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, StagedTerm.scale, enorm_mul, mul_add,
        mul_assoc, ih]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
