-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutPrice
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A summable common price for the ordered connected cut batches -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem allocated_price_summable {I : Type*} {m : ℕ} (hm : m ≤ 2)
    (e : I → ℝ≥0∞) (t : ℝ≥0∞)
    (hE : (∑' i, e i) < ⊤) (hSmall : t * (∑' i, e i) ≤ (2 : ℝ≥0∞)⁻¹) :
    (∑' n : ℕ, ∑' _ : Fin m → Fin (n+2),
      ∑' p : Fin (n+2) → I, 32 * (t^(n+1) * ∏ k, e (p k))) < ⊤ := by
  let E := ∑' i, e i
  let value (n : ℕ) : ℝ := ((n : ℝ)+2)^2 * (1/2)^(n+1)
  have hShift := (summable_nat_add_iff 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1/2 : ℝ)) (by norm_num))
  have hValue : Summable value := by
    refine (hShift.mul_right 2).congr fun n => ?_
    dsimp [value, Function.comp_def]
    push_cast
    rw [show n+2 = (n+1)+1 by omega, pow_succ (1/2 : ℝ)]
    ring
  have hOrder (n : ℕ) :
      (∑' _ : Fin m → Fin (n+2), ∑' p : Fin (n+2) → I,
        32 * (t^(n+1) * ∏ k, e (p k))) ≤
      (32 * E) * ENNReal.ofReal (value n) := by
    have hProd : (∑' p : Fin (n+2) → I, ∏ k, e (p k)) = E^(n+2) := by
      rw [tsum_inputProduct_eq_prod_tsum (fun _ : Fin (n+2) => e)]
      simp [E]
    have hCard : (Fintype.card (Fin m → Fin (n+2)) : ℝ≥0∞) ≤ ((n : ℝ≥0∞)+2)^2 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (le_add_left le_rfl)) hm
    simp_rw [ENNReal.tsum_mul_left, hProd]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hStep : t^(n+1)*E^(n+2) ≤ E*((2 : ℝ≥0∞)⁻¹)^(n+1) := by
      rw [show n+2 = (n+1)+1 by omega, pow_succ E, ← mul_assoc, ← mul_pow, mul_comm ((t * E)^(n+1)) E]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
    calc
      _ = (Fintype.card (Fin m → Fin (n+2)) : ℝ≥0∞) * (32 * (t^(n+1)*E^(n+2))) := by ac_rfl
      _ ≤ ((n : ℝ≥0∞)+2)^2 * (32 * (E*((2 : ℝ≥0∞)⁻¹)^(n+1))) :=
        mul_le_mul' hCard (mul_le_mul' le_rfl hStep)
      _ = _ := by
        dsimp [value]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2:ℝ)),
          ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
          ENNReal.ofReal_one, one_div]
        simp only [ENNReal.ofReal_ofNat]
        ac_rfl
  refine (ENNReal.tsum_le_tsum hOrder).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hE) hValue.tsum_ofReal_lt_top

/-- The common connected-order price stays summable after joining all
ordered allocations of up to two marks. The table and its price are held
fixed across the allocations. -/
theorem finiteWindowGroupedConnectedCutSeries_mass_lt_top_of_orderPrice
    {m : ℕ} (hm : m ≤ 2) (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (e : PlaneInputIndex → ℝ≥0∞) (t δ : ℝ≥0∞) (hδ : δ ≠ 0)
    (hE : (∑' p, e p) < ⊤) (hSmall : t * (∑' p, e p) ≤ (2 : ℝ≥0∞)⁻¹)
    (hCut : ∀ (n : ℕ) (alloc : Fin m → Fin (n+2)),
      δ^m * finiteWindowGroupedCutMass (r := n+1) w g j κ ρ R R U col alloc ≤
        ∑' p : Fin (n+2) → PlaneInputIndex, 32 * (t^(n+1) * ∏ k, e (p k))) :
    (∑' n : ℕ, ∑' alloc : Fin m → Fin (n+2),
      finiteWindowGroupedCutMass (r := n+1) w g j κ ρ R R U col alloc) < ⊤ := by
  apply ENNReal.lt_top_of_mul_ne_top_right _ (pow_ne_zero m hδ)
  simp_rw [← ENNReal.tsum_mul_left]
  exact ((ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hCut n)).trans_lt
    (allocated_price_summable hm e t hE hSmall)).ne

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
