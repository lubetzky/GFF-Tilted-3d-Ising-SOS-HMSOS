-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryTuple
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryUnary
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryRescale
import Mathlib.Tactic

/-! # Ordinary retained-cut prices in the outgoing units -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open GMT20Parameters Packet7R1 TwoRun

theorem outgoingArea_mul_ordinaryEngineering {r : ℕ} (w : Window) (H κ : ℝ)
    (hH : 0 ≤ H) (j : ℕ) (tt : Fin (r+1) → StagedTerm w) :
    let R := stagedScale j
    let M (k : Fin (r+1)) := stagedAnchoredVariation w κ R (stagedScale_pos j) (tt k).kernel
    let f (k : Fin (r+1)) := (tt k).f
    let J (k : Fin (r+1)) := ordinaryJetOrder (tt k).dirs
    ENNReal.ofReal (4/R^2) * ((∏ k, M k) *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, J k) / R^(2*r) * H^(∑ k, f k))) =
      4 * ∏ k, stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel := by
  intro R M f J
  have hR : 0 < R := stagedScale_pos j
  let p (k : Fin (r+1)) := ((H * Real.sqrt R)^(f k) * R^(J k)) * (R^2)⁻¹
  have hp (k : Fin (r+1)) : 0 ≤ p k := by dsimp only [p]; positivity
  have hMass (k : Fin (r+1)) :
      stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel = ENNReal.ofReal (p k) * M k := by
    unfold stagedOrdinaryMass
    rw [ENNReal.ofReal_mul (by dsimp [R, f, J]; positivity : 0 ≤ (H * Real.sqrt R)^(f k) * R^(J k))]
  have hProd : (∏ k, p k) = ((H * Real.sqrt R)^(∑ k, f k) * R^(∑ k, J k)) *
      ((R^2)⁻¹)^(r+1) := by
    simp only [p, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hReal : (4/R^2) * ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, J k) / R^(2*r) * H^(∑ k, f k)) =
      4 * ∏ k, p k := by
    rw [hProd, mul_pow, inv_pow, ← pow_mul, mul_add, mul_one, pow_add]
    field_simp [hR.ne']
  simp only [hMass, Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun k _ => hp k)]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hReal, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  simp only [mul_assoc, mul_left_comm, mul_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
