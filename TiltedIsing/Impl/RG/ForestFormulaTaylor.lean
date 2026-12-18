-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Polynomial Taylor steps for the forest formula

The application in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`], is polynomial. This module
proves the exact multivariate fundamental-theorem-of-calculus step used when merging
forest components; no analyticity or smoothness premise is needed for polynomials.
-/

public section

open scoped BigOperators
open Classical MvPolynomial MeasureTheory

namespace TiltedIsing.Impl.RG

variable {E : Type*} [Fintype E]

/-- Evaluation of a polynomial along an affine line has the expected directional derivative. -/
theorem polynomial_hasDerivAt_affine (p : MvPolynomial E ℝ) (a v : E → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun e => a e + s * v e) p)
      (∑ e, eval (fun e => a e + t * v e) (pderiv e p) * v e) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    convert hp.add hq using 1 <;> simp [add_mul, Finset.sum_add_distrib]
    rfl
  | mul_X p i hp =>
    have hx : HasDerivAt (fun s : ℝ => a i + s * v i) (v i) t := by
      convert (hasDerivAt_const t (a i)).add
        (HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_const t (v i))) using 1
      simp
    convert HasDerivAt.mul hp hx using 1
    · simp only [map_mul, eval_X]
      rfl
    · simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        ring
      · simp [pderiv_X, Pi.single_apply, mul_ite, ite_mul]

omit [Fintype E] in
/-- Continuity of evaluation along an affine line. -/
theorem polynomial_continuous_affine (p : MvPolynomial E ℝ) (a v : E → ℝ) :
    Continuous (fun s : ℝ => eval (fun e => a e + s * v e) p) :=
  p.continuous_eval.comp (continuous_pi fun _ =>
    continuous_const.add (continuous_id.mul continuous_const))

/-- The finite directional Taylor step, with the integral written as a sum of partial
polynomial derivatives. This is exact, not an estimate or a Taylor remainder. -/
theorem polynomial_taylor_step (p : MvPolynomial E ℝ) (a v : E → ℝ) (t : ℝ) :
    eval (fun e => a e + t * v e) p = eval a p +
      ∑ e, ∫ s in (0 : ℝ)..t,
        eval (fun e => a e + s * v e) (pderiv e p) * v e := by
  have hi (e : E) : IntervalIntegrable
      (fun s => eval (fun e => a e + s * v e) (pderiv e p) * v e) volume 0 t :=
    ((polynomial_continuous_affine (pderiv e p) a v).mul continuous_const).intervalIntegrable _ _
  have hsum : IntervalIntegrable
      (fun s => ∑ e, eval (fun e => a e + s * v e) (pderiv e p) * v e) volume 0 t := by
    convert IntervalIntegrable.sum Finset.univ (fun e _ => hi e) using 1
    ext s
    simp
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => polynomial_hasDerivAt_affine p a v s) hsum
  rw [intervalIntegral.integral_finsetSum (fun e _ => hi e)] at hf
  simpa only [zero_mul, add_zero, add_comm] using (eq_add_of_sub_eq hf.symm)

/-- Freeze coordinates outside `S` and move all coordinates in `S` together. -/
@[expose] noncomputable def forestTaylorPoint (S : Finset E) (q : E → ℝ) (t : ℝ) : E → ℝ :=
  fun e => if e ∈ S then t else q e

/-- The component-merging Taylor step: only derivatives in active cross-component
coordinates occur. -/
theorem polynomial_forest_taylor_step (p : MvPolynomial E ℝ) (S : Finset E)
    (q : E → ℝ) (t : ℝ) :
    eval (forestTaylorPoint S q t) p = eval (forestTaylorPoint S q 0) p +
      ∑ e ∈ S, ∫ s in (0 : ℝ)..t, eval (forestTaylorPoint S q s) (pderiv e p) := by
  classical
  let a : E → ℝ := fun e => if e ∈ S then 0 else q e
  let v : E → ℝ := fun e => if e ∈ S then 1 else 0
  have heq s : (fun e => a e + s * v e) = forestTaylorPoint S q s := by
    funext e
    simp only [a, v, forestTaylorPoint]
    split_ifs <;> simp
  have hf := polynomial_taylor_step p a v t
  simp_rw [heq] at hf
  have ha : a = forestTaylorPoint S q 0 := rfl
  rw [ha] at hf
  rw [hf]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · apply Finset.sum_congr rfl
    intro e he
    simp [v, he]
  · intro e _ he
    simp [v, he]

end TiltedIsing.Impl.RG
