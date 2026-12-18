-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorNodalComparison

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A global quadratic lower bound for the fixed comparison symbols -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix
open scoped Matrix

noncomputable section

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. One quadratic lower-bound
constant works for reference Hessians from the compact liquid family.
The displacement is represented in the principal angular square. -/
theorem freeSector_referenceAngular_uniform_lower (K : Set OpenDensitySimplex)
    (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ K, ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ Real.pi) →
      c * ‖x‖ ^ 2 ≤ freeSectorReferenceAngular (freeSectorNodeHessian σ) x := by
  obtain ⟨b, hb, hl⟩ := Transfer.freeLinearPart_uniform_lower K hK
  let d := min (b ^ 2) 1
  let c := d * (4 / Real.pi ^ 2)
  have hd : 0 < d := lt_min (sq_pos_of_pos hb) zero_lt_one
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun σ hσ x hx => ?_⟩
  let y := (Real.sin (x 0), -Real.sin (x 1))
  let H := freeSectorNodeHessian σ
  let P := freeSectorReferenceAngular H x
  let a : Fin 2 → ℝ := fun i => 1 - Real.cos (x i)
  have hP : P = ‖Transfer.freeLinearPart σ y‖ ^ 2 + a 0 ^ 2 + a 1 ^ 2 := by
    rw [freeSector_freeLinearPart_norm_sq]
    simp only [P, freeSectorReferenceAngular, freeSectorReferenceSymbol, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Matrix.cons_val_zero, Matrix.cons_val_one, y, Prod.fst, Prod.snd,
      neg_neg, H, a]
  have hsin (i : Fin 2) : |Real.sin (x i)| ≤ ‖y‖ := by
    fin_cases i
    · exact norm_fst_le y
    · simpa [y] using norm_snd_le y
  have hlin : b ^ 2 * ‖y‖ ^ 2 ≤ ‖Transfer.freeLinearPart σ y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hl σ hσ y) _
  have hcoord (i : Fin 2) : c * (x i) ^ 2 ≤ P := by
    have hq : (Real.sin (x i)) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← sq_abs (Real.sin (x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsin i) _
    have hP' : d * (Real.sin (x i)) ^ 2 ≤ ‖Transfer.freeLinearPart σ y‖ ^ 2 :=
      (mul_le_mul (min_le_left _ _) hq (sq_nonneg _) (sq_nonneg _)).trans hlin
    have ha' : d * a i ^ 2 ≤ a 0 ^ 2 + a 1 ^ 2 := by
      refine (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)).trans ?_
      fin_cases i
      · change a 0 ^ 2 ≤ a 0 ^ 2 + a 1 ^ 2
        exact le_add_of_nonneg_right (sq_nonneg _)
      · change a 1 ^ 2 ≤ a 0 ^ 2 + a 1 ^ 2
        exact le_add_of_nonneg_left (sq_nonneg _)
    have htrig : Real.sin (x i) ^ 2 + a i ^ 2 = 2 * a i := by
      dsimp [a]
      nlinarith only [Real.sin_sq_add_cos_sq (x i)]
    have hlow : (4 / Real.pi ^ 2) * (x i) ^ 2 ≤ 2 * a i := by
      have hcos : (2 / Real.pi ^ 2) * (x i) ^ 2 ≤ a i := by
        dsimp [a]
        linarith only [Real.cos_le_one_sub_mul_cos_sq (hx i)]
      calc
        _ = 2 * ((2 / Real.pi ^ 2) * (x i) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcos (by norm_num)
    calc
      _ = d * ((4 / Real.pi ^ 2) * (x i) ^ 2) := by dsimp [c]; ring
      _ ≤ d * (2 * a i) := mul_le_mul_of_nonneg_left hlow hd.le
      _ = d * (Real.sin (x i)) ^ 2 + d * a i ^ 2 := by rw [← htrig, mul_add]
      _ ≤ P := by rw [hP]; linarith only [hP', ha']
  have hPn : 0 ≤ P := (by positivity : 0 ≤ c * (x 0) ^ 2).trans (hcoord 0)
  have hdiv : 0 ≤ P / c := div_nonneg hPn hc.le
  have hnorm : ‖x‖ ≤ Real.sqrt (P / c) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hdiv).mpr
    rw [sq_abs, le_div_iff₀ hc, mul_comm]
    exact hcoord i
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Real.sq_sqrt hdiv] at hsq
  exact (mul_comm c (‖x‖ ^ 2)) ▸ (le_div_iff₀ hc).mp hsq

end

end TiltedIsing.Impl.RG

end
