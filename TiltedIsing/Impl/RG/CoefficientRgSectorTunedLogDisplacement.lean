-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorFreeLogWeights
public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
import Mathlib.Tactic

/-! # The displacement of tuned weights in the canonical pressure chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The log of a positive ratio loses at most the inverse lower bound
of the two ratios when estimating a displacement in the pressure chart. -/
theorem coefficientRg_abs_log_sub_log_le_of_lowerBound {m x y : ℝ} (hm : 0 < m)
    (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have upper {a b : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
      Real.log a - Real.log b ≤ |a - b| / m := by
    have ha₀ := hm.trans_le ha
    have hb₀ := hm.trans_le hb
    calc
      _ = Real.log (a / b) := (Real.log_div ha₀.ne' hb₀.ne').symm
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)
      _ = (a - b) / b := by field_simp
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb₀.le
      _ ≤ |a - b| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hb
  refine abs_le.mpr ⟨?_, upper hx hy⟩
  have h := upper hy hx
  rw [abs_sub_comm y x] at h
  linarith

/-- The fixed-zero tuning displacement in the orientation-0 gauge controls
the logarithmic displacement in the pressure chart. Given a positive
margin for the free ratios, smallness of the tuning displacement gives
the same margin for the tuned ratios
(Proposition 5.40 [`prop:fixed-zero-tuning`]; Lemma 5.43 [`lem:pressure-equal-density`]; Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance
    (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) {m : ℝ}
    (hm : 0 < m) (h₁ : 2 * m ≤ freeWeights ρ 1 / freeWeights ρ 0)
    (h₂ : 2 * m ≤ freeWeights ρ 2 / freeWeights ρ 0)
    (hsmall : coefficientRgLiquidWeightRatioDistance w ρ ≤ m) :
    ‖coefficientRgLogLiquidCoordinates w -
        coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤
      2 * (coefficientRgLiquidWeightRatioDistance w ρ / m) := by
  let w₀ := coefficientRgOrientedFreeWeights ρ
  let R := coefficientRgLiquidWeightRatioDistance w ρ
  let ratio (W : LiquidHoneycombWeights) (i : Fin 3) :=
    coefficientRgLiquidEdgeWeight W i / coefficientRgLiquidEdgeWeight W 0
  let ref (i : Fin 3) := freeWeights ρ i / freeWeights ρ 0
  have hcomp (W : LiquidHoneycombWeights) (i : Fin 3) :
      |ratio W i - ref i| ≤ coefficientRgLiquidWeightRatioDistance W ρ := by
    unfold coefficientRgLiquidWeightRatioDistance
    simpa only [Real.norm_eq_abs, ratio, ref] using
      PiLp.norm_apply_le (WithLp.toLp 2 (fun i => ratio W i - ref i)) i
  have href (i : Fin 3) : ratio w₀ i = ref i := by
    have he := hcomp w₀ i
    rw [(coefficientRgOrientedFreeWeights_consistent ρ).1, abs_nonpos_iff] at he
    exact sub_eq_zero.mp he
  have hlog (i : Fin 3) (hmin : 2 * m ≤ ref i) :
      |Real.log (ratio w i) - Real.log (ratio w₀ i)| ≤ R / m := by
    have hb : m ≤ ratio w₀ i := by rw [href i]; linarith
    have ha : m ≤ ratio w i := by
      have h := abs_le.mp ((hcomp w i).trans hsmall)
      linarith [h.1]
    have hdiff : |ratio w i - ratio w₀ i| ≤ R := by rw [href i]; exact hcomp w i
    exact (coefficientRg_abs_log_sub_log_le_of_lowerBound hm ha hb).trans
      (div_le_div_of_nonneg_right hdiff hm.le)
  have hcoords (W : LiquidHoneycombWeights) :
      coefficientRgLogLiquidCoordinates W =
        (Real.log (ratio W 1) - Real.log (ratio W 2), -Real.log (ratio W 2)) := by
    change (Real.log (W.b / W.a), Real.log (W.c / W.a)) =
      (Real.log (W.b / W.c) - Real.log (W.a / W.c), -Real.log (W.a / W.c))
    rw [Real.log_div W.b_pos.ne' W.a_pos.ne', Real.log_div W.c_pos.ne' W.a_pos.ne',
      Real.log_div W.b_pos.ne' W.c_pos.ne', Real.log_div W.a_pos.ne' W.c_pos.ne']
    congr 1 <;> ring
  change ‖coefficientRgLogLiquidCoordinates w - coefficientRgLogLiquidCoordinates w₀‖ ≤ _
  rw [hcoords w, hcoords w₀]
  let x := Real.log (ratio w 1) - Real.log (ratio w₀ 1)
  let y := Real.log (ratio w 2) - Real.log (ratio w₀ 2)
  have hx : |x| ≤ R / m := hlog 1 h₁
  have hy : |y| ≤ R / m := hlog 2 h₂
  change max |(Real.log (ratio w 1) - Real.log (ratio w 2)) -
    (Real.log (ratio w₀ 1) - Real.log (ratio w₀ 2))|
      |(-Real.log (ratio w 2)) - (-Real.log (ratio w₀ 2))| ≤ 2 * (R / m)
  rw [show (Real.log (ratio w 1) - Real.log (ratio w 2)) -
    (Real.log (ratio w₀ 1) - Real.log (ratio w₀ 2)) = x + -y by dsimp only [x, y]; ring,
    show (-Real.log (ratio w 2)) - (-Real.log (ratio w₀ 2)) = -y by dsimp only [y]; ring]
  refine max_le ((abs_add_le x (-y)).trans ?_) ?_
  · rw [abs_neg]
    linarith
  · rw [abs_neg]
    linarith [abs_nonneg y]

end TiltedIsing.Impl.RG
