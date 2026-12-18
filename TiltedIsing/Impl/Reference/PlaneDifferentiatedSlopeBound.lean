-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic

/-! # A difference-quotient bound for differentiated plane labels -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The difference quotient of a plane label with at least one retained
derivative is dominated by its weighted variation on a unit ray segment.
Each retained derivative supplies a power of the ray parameter, so the
quotient uses no first spatial moment for these labels. -/
theorem norm_planeLabelTerm_slope_le_of_positiveOrder
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (l : I) [IsFiniteMeasure (U l).variation] (horder : 0 < ordinaryJetOrder (dirs l))
    (N : ℕ) (β : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (t : ℝ) (ht : |t| ≤ 1) :
    ‖slope (fun x : ℝ => planeLabelTerm D deg col dirs U N l β (fun i => x • u i)) 0 t‖ ≤
      (N.factorial : ℝ) * (if deg l = N then
        (planeSlotConst D * R) ^ ordinaryJetOrder (dirs l) * (U l).variation.real Set.univ
      else 0) := by
  classical
  by_cases hN : deg l = N
  · let n := ordinaryJetOrder (dirs l)
    let B := (N.factorial : ℝ) * ((planeSlotConst D * R)^n * (U l).variation.real Set.univ)
    have hB : 0 ≤ B := by
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
        (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _) ENNReal.toReal_nonneg)
    have hzero : planeLabelTerm D deg col dirs U N l β (fun _ => 0) = 0 := by
      have h := norm_planeLabelTerm_le D deg col dirs U N l β (fun _ => 0)
        (R := 0) le_rfl (fun _ => by simp [momentumNorm])
      have hn : (∑ x, (dirs l x).length) ≠ 0 := horder.ne'
      simp [hN, zero_pow hn] at h
      exact h
    simp only [hN, ite_true]
    by_cases ht₀ : t = 0
    · simpa [ht₀, B] using hB
    have hts : 0 < |t| := abs_pos.mpr ht₀
    have hray (i : Fin N) : momentumNorm (D.A (t • u i)) ≤ |t| * R := by
      rw [map_smul]
      have h (p : ℝ × ℝ) : momentumNorm (t • p) = |t| * momentumNorm p := by
        unfold momentumNorm
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_pow, ← mul_add,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
      rw [h]
      exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
    have hterm := norm_planeLabelTerm_le D deg col dirs U N l β (fun i => t • u i)
      (mul_nonneg (abs_nonneg _) hR) hray
    have hscaled :
        ‖planeLabelTerm D deg col dirs U N l β (fun i => t • u i)‖ ≤ |t|^n * B := by
      have hconst : planeSlotConst D * (|t| * R) = |t| * (planeSlotConst D * R) := by ring
      simp only [hN, ite_true, hconst, mul_pow] at hterm
      exact hterm.trans_eq (by unfold B n ordinaryJetOrder; ring)
    simp only [slope_def_module, sub_zero, zero_smul, hzero, norm_smul, Real.norm_eq_abs, abs_inv]
    change |t|⁻¹ * ‖planeLabelTerm D deg col dirs U N l β (fun i => t • u i)‖ ≤ B
    calc
      _ ≤ |t|⁻¹ * (|t|^n * B) := mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = |t|^(n - 1) * B := by
        have hn : n = n - 1 + 1 := by change 0 < n at horder; omega
        conv_lhs => rw [hn, pow_succ]
        field_simp
      _ ≤ B := mul_le_of_le_one_left hB (pow_le_one₀ (abs_nonneg _) ht)
  · simp [slope_def_module, planeLabelTerm, hN]

end TiltedIsing.Impl.Reference.Packet7R1
