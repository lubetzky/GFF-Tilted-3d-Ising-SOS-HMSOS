-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalSeries
import Mathlib.Tactic

/-! # Genuine convergence of spatially rooted complex coefficients

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Finiteness of the actual marked cumulant series proves
absolute convergence coefficient by coefficient, and transfers the
same spatial bound to their complex sum.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The complex coefficient of the actual summed connected series. -/
noncomputable def firstTreeMarkedCoefficientSum {I : Type*} {d : ℕ}
    (X : I → Algebra d) (U : Finset (Fin (2*d))) : ℂ :=
  ∑' i, (monomialBasis d).coord U (X i)

/-- A finite actual marked norm gives absolute convergence of every
coefficient containing the root. The positive spatial weight is
removed only after finiteness has been established. -/
theorem firstTreeMarkedCoefficient_summable_of_norm_ne_top
    {I : Type*} {d : ℕ} (X : I → Algebra d)
    (output : Fin (2*d) → FieldOccurrence) (a : ℝ) (root : Fin (2*d))
    (hs : (∑' i, firstTreeMarkedPolynomialNorm (X i) output a root) ≠ ∞)
    (U : Finset (Fin (2*d))) (hr : root ∈ U) :
    Summable (fun i => ‖(monomialBasis d).coord U (X i)‖) ∧
      Summable (fun i => (monomialBasis d).coord U (X i)) := by
  let q := Real.exp (a*anchoredTreeLength (U.image output))
  have hq : 0 < q := Real.exp_pos _
  have hbound : (∑' i, ENNReal.ofReal ‖(monomialBasis d).coord U (X i)‖)*
      ENNReal.ofReal q ≤ ∑' i, firstTreeMarkedPolynomialNorm (X i) output a root := by
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    have h := Finset.single_le_sum (f := fun V : Finset (Fin (2*d)) =>
      ENNReal.ofReal (if root ∈ V then ‖(monomialBasis d).coord V (X i)‖ *
        Real.exp (a*anchoredTreeLength (V.image output)) else 0))
      (fun _ _ => bot_le) (Finset.mem_univ U)
    simpa only [firstTreeMarkedPolynomialNorm,hr,ite_true,q,
      ENNReal.ofReal_mul (norm_nonneg _)] using h
  have hn : (∑' i, ENNReal.ofReal ‖(monomialBasis d).coord U (X i)‖) ≠ ∞ := by
    intro ht
    rw [ht,ENNReal.top_mul (show ENNReal.ofReal q ≠ 0 by simpa using hq)] at hbound
    exact hs (top_le_iff.mp hbound)
  have hsum : Summable (fun i => ‖(monomialBasis d).coord U (X i)‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hn
  exact ⟨hsum,hsum.of_norm⟩

/-- The summed complex coefficients retain the same marked spatial
bound. The right side is the norm of the actual series, not a norm of
an independently defined positive effective coefficient. -/
theorem firstTreeMarkedCoefficientSum_norm_le {I : Type*} {d : ℕ}
    (X : I → Algebra d) (output : Fin (2*d) → FieldOccurrence)
    (a : ℝ) (root : Fin (2*d)) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖firstTreeMarkedCoefficientSum X U‖*
        Real.exp (a*anchoredTreeLength (U.image output)) else 0)) ≤
      ∑' i, firstTreeMarkedPolynomialNorm (X i) output a root := by
  unfold firstTreeMarkedPolynomialNorm
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_le_sum
  intro U hU
  by_cases hr : root ∈ U
  · simp only [hr,ite_true,ENNReal.ofReal_mul (norm_nonneg _),ENNReal.tsum_mul_right]
    apply mul_le_mul_of_nonneg_right _ bot_le
    simpa only [firstTreeMarkedCoefficientSum,ofReal_norm_eq_enorm] using
      (enorm_tsum_le_tsum_enorm (f := fun i => (monomialBasis d).coord U (X i)))
  · simp [hr]

end TiltedIsing.Impl.RG
