-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutSeries
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant

/-! # Quadratic budget for the grouped connected cut series -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open scoped ENNReal BigOperators

/-- Summing all ordered allocations of up to two marks preserves the
quadratic activity factor in the common connected-order price. -/
theorem finiteWindowGroupedConnectedCutSeries_mass_le_of_orderPrice :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {m : ℕ}, m ≤ 2 → ∀ (w : Window) (g : ℝ) (j : ℕ)
        [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
        (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
        (U : SelectedPlaneWords) (col : Fin m → Fin 3)
        (e : PlaneInputIndex → ℝ≥0∞) (t δ : ℝ≥0∞),
        let E := ∑' p, e p
        t * E ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ (n : ℕ) (alloc : Fin m → Fin (n+2)),
          δ^m * finiteWindowGroupedCutMass (r := n+1) w g j κ ρ R R U col alloc ≤
            ∑' p : Fin (n+2) → PlaneInputIndex, 32 * (t^(n+1) * ∏ k, e (p k))) →
        δ^m * (∑' n : ℕ, ∑' alloc : Fin m → Fin (n+2),
          finiteWindowGroupedCutMass (r := n+1) w g j κ ρ R R U col alloc) ≤ C * t * E^2 := by
  let value (n : ℕ) : ℝ := ((n : ℝ)+2)^2 * (1/2)^n
  have hShift := (summable_nat_add_iff 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1/2 : ℝ)) (by norm_num))
  have hValue : Summable value := by
    refine (hShift.mul_right 4).congr fun n => ?_
    dsimp [value, Function.comp_def]
    push_cast
    rw [show n+2 = (n+1)+1 by omega, pow_succ (1/2 : ℝ), pow_succ (1/2 : ℝ)]
    ring
  let C := 32 * ∑' n, ENNReal.ofReal (value n)
  refine ⟨C, ENNReal.mul_lt_top (by norm_num) hValue.tsum_ofReal_lt_top, ?_⟩
  intro m hm w g j _ κ ρ R _ U col e t δ E hSmall hCut
  have hOrder (n : ℕ) :
      (∑' _ : Fin m → Fin (n+2), ∑' p : Fin (n+2) → PlaneInputIndex,
        32 * (t^(n+1) * ∏ k, e (p k))) ≤
      (32 * t * E^2) * ENNReal.ofReal (value n) := by
    have hProd : (∑' p : Fin (n+2) → PlaneInputIndex, ∏ k, e (p k)) = E^(n+2) := by
      rw [tsum_inputProduct_eq_prod_tsum (fun _ : Fin (n+2) => e)]
      simp [E]
    have hCard : (Fintype.card (Fin m → Fin (n+2)) : ℝ≥0∞) ≤ ((n : ℝ≥0∞)+2)^2 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (le_add_left le_rfl)) hm
    have hStep : t^(n+1)*E^(n+2) ≤ (t*E^2)*((2 : ℝ≥0∞)⁻¹)^n := by
      rw [show t^(n+1)*E^(n+2) = (t*E^2)*(t*E)^n by
        rw [pow_succ t, pow_add E, mul_pow]
        ac_rfl]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
    simp_rw [ENNReal.tsum_mul_left, hProd]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = (Fintype.card (Fin m → Fin (n+2)) : ℝ≥0∞) * (32 * (t^(n+1)*E^(n+2))) := by ac_rfl
      _ ≤ ((n : ℝ≥0∞)+2)^2 * (32 * ((t*E^2)*((2 : ℝ≥0∞)⁻¹)^n)) :=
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
  simp_rw [← ENNReal.tsum_mul_left]
  refine ((ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hCut n)).trans
    (ENNReal.tsum_le_tsum hOrder)).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  dsimp only [C]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
