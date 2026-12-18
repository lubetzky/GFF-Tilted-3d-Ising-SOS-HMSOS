-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationFactorials
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # All-order owner factorials in the connected retained-cut series -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The connected retained-cut series can absorb the product of the
ordered owner factorials at every source order. The geometric reserve
is independent of the order, and the prefactor is quadratic in the
incoming activity. -/
theorem packet9RouteB_connectedOwnerPrice_tsum_le
    (m : ℕ) (t E : ℝ≥0∞) (hSmall : t * E ≤ (2 : ℝ≥0∞)⁻¹) :
    (∑' n : ℕ, ∑ owner : Fin m → Fin (n+2),
        (((∏ i, (Fintype.card {l : Fin m // owner l = i}).factorial : ℕ) : ℝ≥0∞) /
          (m.factorial : ℝ≥0∞)) * (t^(n+1) * E^(n+2))) ≤
      (2 : ℝ≥0∞)^(m+2) * (t * E^2) := by
  classical
  have hFact (n : ℕ) :
      (∑ owner : Fin m → Fin (n+2),
        (((∏ i, (Fintype.card {l : Fin m // owner l = i}).factorial : ℕ) : ℝ≥0∞) /
          (m.factorial : ℝ≥0∞))) = ↑((m + (n+1)).choose m) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [sourceAllocation_sum_fiberFactorials m (n+1), Nat.cast_mul]
    rw [mul_comm ((m.factorial : ℕ) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top _),
      mul_one]
  have hSeries :
      (∑' n : ℕ, (↑((m+n).choose m) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^n) =
        (2 : ℝ≥0∞)^(m+1) := by
    let r : ℝ := 1/2
    have hr : ‖r‖ < 1 := by norm_num [r]
    have heq : ∀ n : ℕ,
        (↑((m+n).choose m) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^n =
          ENNReal.ofReal (((m+n).choose m : ℝ) * r^n) := by
      intro n
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity [r])]
      simp [r]
    simp_rw [heq, add_comm m]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity [r])
      (summable_choose_mul_geometric_of_norm_lt_one m hr),
      tsum_choose_mul_geometric_of_norm_lt_one m hr, one_div, ← inv_pow]
    have h : (1 - r)⁻¹ = (2 : ℝ) := by norm_num [r]
    rw [h, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, Nat.add_comm 1 m]
  calc
    _ = ∑' n : ℕ, (↑((m + (n+1)).choose m) : ℝ≥0∞) * (t^(n+1) * E^(n+2)) := by
      simp_rw [← Finset.sum_mul, hFact]
    _ ≤ ∑' n : ℕ, (↑((m + (n+1)).choose m) : ℝ≥0∞) *
        ((t * E^2) * ((2 : ℝ≥0∞)⁻¹)^n) := by
      refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_
      rw [show t^(n+1)*E^(n+2) = (t*E^2)*(t*E)^n by
        rw [pow_succ t, pow_add E, mul_pow]
        ac_rfl]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
    _ = (2 * (t * E^2)) * (∑' n : ℕ,
        (↑((m + (n+1)).choose m) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^(n+1)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [pow_succ ((2 : ℝ≥0∞)⁻¹) n]
      have hTwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      calc
        _ = ((2 : ℝ≥0∞) * 2⁻¹) * ((t * E^2) *
            (↑((m + (n+1)).choose m) * ((2 : ℝ≥0∞)⁻¹)^n)) := by rw [hTwo, one_mul]; ac_rfl
        _ = _ := by ac_rfl
    _ ≤ 2 * (t * E^2) * (2 : ℝ≥0∞)^(m+1) := by
      refine mul_le_mul' le_rfl ?_
      exact (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
        (fun n => (↑((m+n).choose m) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^n)).trans_eq hSeries
    _ = _ := by rw [pow_succ' (2 : ℝ≥0∞) (m+1)]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
