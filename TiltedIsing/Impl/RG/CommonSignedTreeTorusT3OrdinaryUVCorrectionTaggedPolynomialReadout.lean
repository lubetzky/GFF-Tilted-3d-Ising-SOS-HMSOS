-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # From finite tag polynomials to the mixed quartic readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MvPolynomial

private theorem analyticAt_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (x : σ → ℂ) :
    AnalyticAt ℂ (fun y => eval y P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using analyticAt_const (v := a) (x := x)
  | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
  | mul_X P j hP =>
      simpa only [map_mul, eval_X, ContinuousLinearMap.proj_apply] using hP.fun_mul ((ContinuousLinearMap.proj j : (σ → ℂ) →L[ℂ] ℂ).analyticAt x)

private theorem fderiv_eval_single {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℂ) (x : σ → ℂ) (i : σ) :
    fderiv ℂ (fun y => eval y P) x (Pi.single i 1) = eval x (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add]
    rw [fderiv_fun_add (analyticAt_eval P x).differentiableAt
      (analyticAt_eval Q x).differentiableAt, add_apply, hP, hQ]
  | mul_X P j hP =>
    have hp : eval x (pderiv i (X j : MvPolynomial σ ℂ)) =
        (Pi.single i (1 : ℂ) : σ → ℂ) j := by
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    simp only [map_mul, eval_X, pderiv_mul, map_add, hp]
    have hj : DifferentiableAt ℂ (fun y : σ → ℂ => y j) x :=
      (ContinuousLinearMap.proj j : (σ → ℂ) →L[ℂ] ℂ).differentiableAt
    rw [fderiv_fun_mul (analyticAt_eval P x).differentiableAt hj]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change eval x P * (fderiv ℂ (fun y : σ → ℂ => y j) x) (Pi.single i 1) +
        x j * (fderiv ℂ (fun y => eval y P) x) (Pi.single i 1) =
      eval x (pderiv i P) * x j + eval x P * (Pi.single i (1 : ℂ) : σ → ℂ) j
    have hproj : HasFDerivAt (fun y : σ → ℂ => y j) (ContinuousLinearMap.proj j) x :=
      (ContinuousLinearMap.proj j : (σ → ℂ) →L[ℂ] ℂ).hasFDerivAt
    rw [hproj.fderiv, hP]
    simp only [ContinuousLinearMap.proj_apply]
    ring

private noncomputable def taggedPartials {ι : Type*} :
    {k : ℕ} → (Fin k → Option ι) → MvPolynomial (Option ι) ℂ → MvPolynomial (Option ι) ℂ
  | 0, _, P => P
  | _+1, tags, P => pderiv (tags 0) (taggedPartials (Fin.tail tags) P)

private theorem iteratedFDeriv_eval_tags {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (Option ι) ℂ) {k : ℕ} (tags : Fin k → Option ι) (x : Option ι → ℂ) :
    iteratedFDeriv ℂ k (fun y => eval y P) x (fun i => Pi.single (tags i) 1) =
      eval x (taggedPartials tags P) := by
  induction k generalizing x with
  | zero => simp [taggedPartials]
  | succ k ih =>
    let v (i : Fin (k+1)) : Option ι → ℂ := Pi.single (tags i) 1
    have hDiff := ((analyticAt_eval P x).contDiffAt :
      ContDiffAt ℂ (k+1 : ℕ) (fun y => eval y P) x).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    change iteratedFDeriv ℂ (k+1) (fun y => eval y P) x v = _
    rw [hDiff.iteratedFDeriv_succ_apply_left' (m := v)]
    have h : (fun y => iteratedFDeriv ℂ k (fun t => eval t P) y (Fin.tail v)) =
        fun y => eval y (taggedPartials (Fin.tail tags) P) :=
      funext fun y => ih (Fin.tail tags) y
    rw [h]
    exact fderiv_eval_single _ x (tags 0)

private theorem factorialWeight_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Option ι →₀ ℕ) (i : Option ι) :
    (∏ j : Option ι, (((μ + Finsupp.single i 1 : Option ι →₀ ℕ) j).factorial : ℂ)) =
      (μ i + 1 : ℂ) * ∏ j : Option ι, ((μ j).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, (((μ + Finsupp.single i 1 : Option ι →₀ ℕ) j).factorial : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, ((μ j).factorial : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]

private theorem taggedPartials_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (Option ι) ℂ) {k : ℕ} (tags : Fin k → Option ι) (μ : Option ι →₀ ℕ) :
    (taggedPartials tags P).coeff μ * (∏ j : Option ι, ((μ j).factorial : ℂ)) =
      P.coeff (μ + physicalT3ChildTagCount tags) *
        ∏ j : Option ι, (((μ + physicalT3ChildTagCount tags) j).factorial : ℂ) := by
  induction k generalizing μ with
  | zero => simp [taggedPartials, physicalT3ChildTagCount]
  | succ k ih =>
    have hc : physicalT3ChildTagCount tags =
        Finsupp.single (tags 0) 1 + physicalT3ChildTagCount (Fin.tail tags) := by
      simp only [physicalT3ChildTagCount, Fin.sum_univ_succ]
      rfl
    rw [taggedPartials, coeff_pderiv, mul_assoc, ← factorialWeight_add_single,
      ih (Fin.tail tags), hc, ← add_assoc]

/-- A mixed directional derivative divided by the individual tag
factorials reads exactly the ordinary monomial coefficient. This is
the normalization used by the tagged finite-section quartic, including
when several primitive occurrences share a tag. -/
theorem physicalT3_taggedPolynomial_iteratedFDeriv_eq_coeff {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : MvPolynomial (Option ι) ℂ)
    {k : ℕ} (tags : Fin k → Option ι) :
    let factorial : ℂ := ∏ j : Option ι,
      (((Finset.univ.filter (fun i => tags i = j)).card.factorial : ℕ) : ℂ)
    factorial⁻¹ * iteratedFDeriv ℂ k (fun t => eval t P) 0 (fun i => Pi.single (tags i) 1) =
      P.coeff (physicalT3ChildTagCount tags) := by
  intro factorial
  have hf : factorial = ∏ j : Option ι, (((physicalT3ChildTagCount tags) j).factorial : ℂ) := by
    simp only [factorial, physicalT3_childTagCount_apply]
  have hne : factorial ≠ 0 := by
    rw [hf]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Nat.factorial_ne_zero ((physicalT3ChildTagCount tags) i)
  have h := taggedPartials_coeff P tags 0
  simp only [Finsupp.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one,
    mul_one, zero_add] at h
  rw [iteratedFDeriv_eval_tags, show eval (0 : Option ι → ℂ) = constantCoeff from eval_zero]
  change factorial⁻¹ * (taggedPartials tags P).coeff 0 = _
  rw [h, ← hf, mul_comm (P.coeff _), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Expand the coefficient of a finite native child product on the
original ordered slots. A multidegree from a fast connected history
can be assigned to a single child in this convolution. -/
theorem physicalT3_taggedProduct_coeff {ι I : Type*} [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : I → MvPolynomial (Option ι) ℂ) (ν : Option ι →₀ ℕ) :
    (∏ i, P i).coeff ν =
      ∑ deg ∈ Fintype.piFinset (fun i => (P i).support),
        if (∑ i, deg i) = ν then ∏ i, (P i).coeff (deg i) else 0 := by
  classical
  calc
    _ = (∏ i, ∑ d ∈ (P i).support, monomial d ((P i).coeff d)).coeff ν := by
      exact congrArg (fun Q : MvPolynomial (Option ι) ℂ => Q.coeff ν)
        (Finset.prod_congr rfl fun i _ => (P i).as_sum)
    _ = _ := by
      rw [Finset.prod_univ_sum]
      simp_rw [← monomial_sum_prod, coeff_sum, coeff_monomial]

end TiltedIsing.Impl.RG.Packet3

