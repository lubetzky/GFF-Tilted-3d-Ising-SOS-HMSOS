-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledCountedSubsets
import all TiltedIsing.Impl.Reference.SelectedOrdinaryScaledOrders
import Mathlib.Tactic

/-! # Connected-order normalization of the labelled placement bound -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The connected-order factorial converts the counted branching factor
to a geometric bound in the number of additional inputs. The same bound
applies when one factor is a signed input difference. -/
theorem labelledConnected_orderBudget
    {b : ℕ} (hb : 0 < b) (f k : Fin (b+1) → ℕ)
    (R ρ θ : ℝ) (hR : 0 < R) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (w : Fin (b+1) → ℝ≥0∞) :
    let α := ENNReal.ofReal (((b+1).factorial : ℝ)⁻¹)
    let power := ENNReal.ofReal
      (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i) / R^2)
    let branching := ENNReal.ofReal
      (((b-1).factorial : ℝ) / 4^(b+1) * θ^b * ρ^(∑ i, f i))
    let e i := ENNReal.ofReal (ρ^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) * w i
    α * ((∏ i, w i) * (power * branching)) ≤
      ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ b * ∏ i, e i := by
  intro α power branching e
  let β := ((b-1).factorial : ℝ) / 4^(b+1) * θ^b
  let p (i : Fin (b+1)) := (Real.sqrt R)^(f i) * R^(k i) / R^2
  have hp (i : Fin (b+1)) : 0 ≤ p i := by dsimp [p]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hα : 0 ≤ (((b+1).factorial : ℝ)⁻¹) := by positivity
  have hαβ : α * ENNReal.ofReal β ≤ ENNReal.ofReal θ ^ b := by
    rw [← ENNReal.ofReal_pow hθ]
    change ENNReal.ofReal (((b+1).factorial : ℝ)⁻¹) * ENNReal.ofReal β ≤ _
    rw [← ENNReal.ofReal_mul hα]
    apply ENNReal.ofReal_le_ofReal
    simpa only [ite_eq_right hb.ne'] using ordinaryConnectedOrder_factorial_le b hθ
  have hpower : power = ENNReal.ofReal (R^2) * ∏ i, ENNReal.ofReal (p i) := by
    change ENNReal.ofReal (R^2 * ∏ i, p i) = _
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ R^2), ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => hp i
  have hbranching : branching = ENNReal.ofReal β * ∏ i, ENNReal.ofReal (ρ^(f i)) := by
    change ENNReal.ofReal (β * ρ^(∑ i, f i)) = _
    rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_mul hβ,
      ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => pow_nonneg hρ _
  have he : (∏ i, e i) =
      (∏ i, ENNReal.ofReal (p i)) * (∏ i, ENNReal.ofReal (ρ^(f i))) * ∏ i, w i := by
    have hs (i : Fin (b+1)) : e i =
        ENNReal.ofReal (p i) * ENNReal.ofReal (ρ^(f i)) * w i := by
      have h : ρ^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2 = p i * ρ^(f i) := by
        dsimp only [p]
        ring
      dsimp only [e]
      rw [h, ENNReal.ofReal_mul (hp i)]
    simp only [hs, Finset.prod_mul_distrib]
  rw [hpower, hbranching, he]
  calc
    _ = ENNReal.ofReal (R^2) * (α * ENNReal.ofReal β) *
        ((∏ i, ENNReal.ofReal (p i)) * (∏ i, ENNReal.ofReal (ρ^(f i))) * ∏ i, w i) := by
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hαβ) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
