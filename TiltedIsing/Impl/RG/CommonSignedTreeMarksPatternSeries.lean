-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPatternBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksUnionRoot
import Mathlib.Tactic

/-! # The uniformly small positive correction series -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3 Weak51 Filter
open scoped Classical BigOperators ENNReal NNReal

/-- The positive series pinned in the union of the actual child
supports is bounded uniformly on the selected subdisc. -/
theorem correctionPattern_unionSeries_le_of_packet4
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support κF : Pos}
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) (hP : Packet4 S κF R)
    (a c : Pos) (ha : a.val ≤ S.a.val) (hc : 2 * c.val * Real.exp 1 ≤ 16 / S.ε.val)
    (hs : S.s.val ≤ 1)
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (G : Pos) (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G.val) :
    ∃ (A : Pos) (r : ℝ≥0), 0 < r ∧ r ≤ R ∧
      Along S fun d T => ∀ ρ : ℝ≥0, ρ ≤ r → ∀ root : FieldOccurrence,
        letI : DecidableEq FieldOccurrence := Classical.decEq _
        (∑' q : ℕ, (∑' p : Fin (q+1) → CorrectionPattern,
          if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
            firstTreePatternTupleWeight correctionPatternSupport
              (correctionPatternActivity T a c ρ) k p else 0) /
                ((q+1).factorial : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * A.val * (d + ρ.val)) := by
  let X : Pos := ⟨(8 * G.val)⁻¹, by positivity [G.property]⟩
  obtain ⟨A, r, hr, hrR, hAct⟩ := correctionPattern_smallActivity_of_packet4 S hR hP a c X ha hc hs
  refine ⟨A, r, hr, hrR, ?_⟩
  filter_upwards [hAct] with β hAct
  intro ht t i sites ρ hρ root
  let T := run S β ht t i sites
  let d := coefficientRgMovingScale S.B.val S.q.val β
  let δ : ℝ := A.val * (d + ρ.val)
  have hd : 0 ≤ d := mul_nonneg S.B.property.le (Real.exp_nonneg _)
  have hδ : 0 ≤ δ := mul_nonneg A.property.le (add_nonneg hd (NNReal.coe_nonneg ρ))
  obtain ⟨hsmall, hactivity⟩ := hAct ht t i sites ρ hρ
  refine (correctionUnionRoot_le_patternSeries correctionPatternSupport
    (correctionPatternActivity T a c ρ) k hk root).trans ?_
  refine (firstTreePatternSeries_bound correctionPatternSupport (correctionPatternActivity T a c ρ)
    k 1 one_pos (ENNReal.ofReal G.val) (ENNReal.ofReal δ) hrow ?_ root).trans ?_
  · intro x
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (hactivity x)
    by_cases hp : x ∈ correctionPatternSupport p
    · simp only [if_pos hp]; exact le_rfl
    · simp only [if_neg hp]; exact le_rfl
  have hq : (4 : ℝ≥0∞) * (ENNReal.ofReal G.val * ENNReal.ofReal δ / ENNReal.ofReal 1) ≤
      ENNReal.ofReal (1 / 2) := by
    simp only [ENNReal.ofReal_one, div_one]
    rw [← ENNReal.ofReal_mul G.property.le, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    change δ ≤ (8 * G.val)⁻¹ at hsmall
    have h := (le_div_iff₀ (mul_pos (by norm_num) G.property)).mp
      (show δ ≤ 1 / (8 * G.val) by simpa [one_div] using hsmall)
    nlinarith only [h]
  have hhalf : ENNReal.ofReal (1 / 2) ≤
      1 - 4 * (ENNReal.ofReal G.val * ENNReal.ofReal δ / ENNReal.ofReal 1) := by
    have hhalfCast : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hhalfCast] at hq ⊢
    have he := tsub_le_tsub_left hq (1 : ℝ≥0∞)
    norm_num at he
    simpa only [ENNReal.ofReal_one, div_one, one_div] using he
  refine (ENNReal.div_le_div_left hhalf _).trans_eq ?_
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1/2),
    ← ENNReal.ofReal_mul hδ]
  congr 1
  dsimp only [δ]
  ring

end TiltedIsing.Impl.RG.P188
