-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeMixedTestBudget
public import TiltedIsing.Impl.RG.RenormalizedTreeCoupledTaylor
import Mathlib.Tactic

/-!
# Passing the actual dual Taylor subtraction through spatial series

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A child R differentiates its coupled parent test.
The proofs below justify that derivative before passing it through a
series. Both the differentiated series and the subtracted series are
absolutely convergent. The budget is on raw test jets, not on the result
of any distributional child evaluation.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The value and the first derivative of a budgeted test are controlled
by the zeroth and first jet budgets. -/
theorem RenormalizedMixedTestBudget.value_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {b : ℕ → ℝ} {F : E → ℂ}
    (hF : RenormalizedMixedTestBudget r b F) (hr : 1 ≤ r) (x : E) :
    ‖F x‖ ≤ b 0 ∧ ‖fderiv ℝ F x‖ ≤ b 1 := by
  constructor
  · simpa only [norm_iteratedFDeriv_zero] using hF.bound 0 (Nat.zero_le _) x
  · simpa only [norm_iteratedFDeriv_one] using hF.bound 1 hr x

/-- Differentiation along any actual affine child direction commutes
with an absolutely convergent spatial series. The affine displacement
may involve several children at once. -/
theorem renormalizedMixedTestSeries_affine_deriv {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : I → E → ℂ) (b : ℕ → I → ℝ)
    (hF : ∀ i, RenormalizedMixedTestBudget 1 (fun k => b k i) (F i))
    (hb : ∀ k ≤ 1, Summable (b k)) (c d : E) (t : ℝ) :
    Summable (fun i => ‖deriv (fun u : ℝ => F i (c + u • d)) t‖) ∧
      deriv (fun u : ℝ => ∑' i, F i (c + u • d)) t =
        ∑' i, deriv (fun u : ℝ => F i (c + u • d)) t := by
  have hd (i : I) : Differentiable ℝ (F i) :=
    (hF i).smooth.differentiable (by simp)
  have hp (u : ℝ) : HasDerivAt (fun v : ℝ => c + v • d) d u := by
    simpa using (((hasDerivAt_id u).smul_const d).const_add c)
  have hder (i : I) (u : ℝ) : HasDerivAt (fun v : ℝ => F i (c + v • d))
      (fderiv ℝ (F i) (c + u • d) d) u := by
    simpa only [Function.comp_def] using (hd i _).hasFDerivAt.comp_hasDerivAt u (hp u)
  have hbound (i : I) (u : ℝ) :
      ‖fderiv ℝ (F i) (c + u • d) d‖ ≤ b 1 i * ‖d‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hF i).value_fderiv le_rfl _).2 (norm_nonneg _))
  have hsum := (hb 1 le_rfl).mul_right ‖d‖
  have hval : Summable (fun i => F i (c + t • d)) :=
    .of_norm_bounded (hb 0 (by omega)) (fun i => ((hF i).value_fderiv le_rfl _).1)
  have hnorm : Summable (fun i => ‖deriv (fun u : ℝ => F i (c + u • d)) t‖) := by
    apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [(hder i t).deriv]
    exact hbound i t
  refine ⟨hnorm, (hasDerivAt_tsum hsum hder hbound hval t).deriv.trans ?_⟩
  exact tsum_congr (fun i => (hder i t).deriv.symm)

/-- A raw first-jet budget bounds the actual quadratic dual R; its
directional derivative is taken on the whole coupled test. This bound
is for convergence, before the sharper second-order gain is applied. -/
theorem renormalizedQuadraticRemainder_budget
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (b : ℕ → ℝ)
    (hF : RenormalizedMixedTestBudget 1 b F) (x : RenormalizedPositions 2) :
    ‖renormalizedTestRemainder 2 α F x‖ ≤
      2 * b 0 + b 1 * ‖x - renormalizedCollapsed x‖ := by
  have hd := hF.smooth.differentiable (by simp : (1 : ℕ∞ω) ≠ 0)
  rw [renormalizedTestRemainder, renormalizedTestLocalization, if_pos hα,
    renormalizedTaylorPath_deriv F hd x]
  calc
    _ ≤ ‖F x‖ + (‖F (renormalizedCollapsed x)‖ +
        ‖fderiv ℝ F (renormalizedCollapsed x) (x - renormalizedCollapsed x)‖) :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
      have hv := (hF.value_fderiv le_rfl x).1
      have hc := (hF.value_fderiv le_rfl (renormalizedCollapsed x)).1
      have hder := (ContinuousLinearMap.le_opNorm (fderiv ℝ F (renormalizedCollapsed x))
        (x - renormalizedCollapsed x)).trans
          (mul_le_mul_of_nonneg_right
            (hF.value_fderiv le_rfl (renormalizedCollapsed x)).2 (norm_nonneg _))
      linarith

/-- Quadratic R commutes with spatial summation for every same-flavor
black/white ordering. Absolute convergence of the differentiated Taylor
term and of the resulting remainder is derived from the raw budgets.
This is the interchange needed before invoking a child slope or R₀
endpoint in the recursive vertex estimate (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedQuadraticRemainder_tsum {I : Type*}
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : I → RenormalizedTest 2) (b : ℕ → I → ℝ)
    (hF : ∀ i, RenormalizedMixedTestBudget 1 (fun k => b k i) (F i))
    (hb : ∀ k ≤ 1, Summable (b k)) (x : RenormalizedPositions 2) :
    Summable (fun i => ‖renormalizedTestRemainder 2 α (F i) x‖) ∧
      renormalizedTestRemainder 2 α (fun y => ∑' i, F i y) x =
        ∑' i, renormalizedTestRemainder 2 α (F i) x := by
  have hs (y : RenormalizedPositions 2) : Summable (fun i => F i y) :=
    .of_norm_bounded (hb 0 (by omega)) (fun i => ((hF i).value_fderiv le_rfl y).1)
  have hp (t : ℝ) :
      renormalizedCollapsed x + t • (x - renormalizedCollapsed x) =
        renormalizedTaylorPath x t := by
    funext j
    rfl
  have hh := renormalizedMixedTestSeries_affine_deriv F b hF hb
    (renormalizedCollapsed x) (x - renormalizedCollapsed x) 0
  simp_rw [hp] at hh
  have hmajor : Summable (fun i => 2 * b 0 i + b 1 i * ‖x - renormalizedCollapsed x‖) :=
    ((hb 0 (by omega)).mul_left 2).add ((hb 1 le_rfl).mul_right _)
  have habs := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => renormalizedQuadraticRemainder_budget α hα (F i) _ (hF i) x)
  refine ⟨habs, ?_⟩
  simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
  rw [hh.2, (hs x).tsum_sub ((hs _).add hh.1.of_norm),
    (hs _).tsum_add hh.1.of_norm]

/-- The actual dual R commutes with absolutely convergent spatial
series in EVERY field degree and label ordering. In the quadratic branch
the derivative interchange is proved, and in the quartic branch both
evaluation series are proved absolutely convergent. -/
theorem renormalizedTestRemainder_tsum {I : Type*}
    (n : ℕ) (α : Fin n → Fin 4)
    (F : I → RenormalizedTest n) (b : ℕ → I → ℝ)
    (hF : ∀ i, RenormalizedMixedTestBudget 1 (fun k => b k i) (F i))
    (hb : ∀ k ≤ 1, Summable (b k)) (x : RenormalizedPositions n) :
    Summable (fun i => ‖renormalizedTestRemainder n α (F i) x‖) ∧
      renormalizedTestRemainder n α (fun y => ∑' i, F i y) x =
        ∑' i, renormalizedTestRemainder n α (F i) x := by
  have hs (y : RenormalizedPositions n) : Summable (fun i => F i y) :=
    .of_norm_bounded (hb 0 (by omega)) (fun i => ((hF i).value_fderiv le_rfl y).1)
  rcases n with (_ | (_ | (_ | (_ | (_ | n)))))
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using
      And.intro (hs x).norm (rfl : (∑' i, F i x) = ∑' i, F i x)
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using
      And.intro (hs x).norm (rfl : (∑' i, F i x) = ∑' i, F i x)
  · by_cases hα : InfraredQuadraticLabels α
    · exact renormalizedQuadraticRemainder_tsum α hα F b hF hb x
    · simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα] using
        And.intro (hs x).norm (rfl : (∑' i, F i x) = ∑' i, F i x)
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using
      And.intro (hs x).norm (rfl : (∑' i, F i x) = ∑' i, F i x)
  · by_cases hα : Function.Injective α
    · simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
      exact ⟨((hs x).sub (hs (renormalizedCollapsed x))).norm,
        ((hs x).tsum_sub (hs (renormalizedCollapsed x))).symm⟩
    · simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα] using
        And.intro (hs x).norm (rfl : (∑' i, F i x) = ∑' i, F i x)
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using
      And.intro (hs x).norm (rfl : (∑' i, F i x) = ∑' i, F i x)

/-- The derivative distribution at a prescribed local slope endpoint
commutes with spatial series. The factor −i is retained from the actual
Fourier convention, and convergence of the derivative series is proved
before multiplying it by that factor (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedLocalDerivative_tsum {I : Type*}
    (axis : Fin 2) (F : I → RenormalizedTest 2) (b : ℕ → I → ℝ)
    (hF : ∀ i, RenormalizedMixedTestBudget 1 (fun k => b k i) (F i))
    (hb : ∀ k ≤ 1, Summable (b k)) (a : ℤ × ℤ) :
    Summable (fun i => ‖renormalizedLocalDerivative axis (F i) a‖) ∧
      renormalizedLocalDerivative axis (fun y => ∑' i, F i y) a =
        ∑' i, renormalizedLocalDerivative axis (F i) a := by
  have hh := renormalizedMixedTestSeries_affine_deriv F b hF hb
    (fun _ => rgIntegerDisplacement a) (renormalizedLocalDirection axis) 0
  have hp (t : ℝ) :
      (fun _ => rgIntegerDisplacement a) + t • renormalizedLocalDirection axis =
        (fun i => rgIntegerDisplacement a + t • renormalizedLocalDirection axis i) := rfl
  simp_rw [hp] at hh
  constructor
  · have hs := (hh.1.of_norm).mul_left (-Complex.I)
    exact hs.norm
  · simp only [renormalizedLocalDerivative, hh.2, tsum_mul_left]

/-- The concrete second-jet budget supplies the quadratic Taylor gain
on the whole coupled test. Only two derivatives are needed; analyticity
or infinite smoothness is not assumed. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuadraticRemainder_secondBudget
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (b : ℕ → ℝ)
    (hF : RenormalizedMixedTestBudget 2 b F) (x : RenormalizedPositions 2) :
    ‖renormalizedTestRemainder 2 α F x‖ ≤
      b 2 * ‖x - renormalizedCollapsed x‖ ^ 2 := by
  let c := renormalizedCollapsed x
  let d := x - c
  let f : ℝ → ℂ := fun t => F (c + t • d)
  let f' : ℝ → ℂ := fun t => fderiv ℝ F (c + t • d) d
  let f'' : ℝ → ℂ := fun t => (fderiv ℝ (fderiv ℝ F) (c + t • d) d) d
  have hFd : Differentiable ℝ F := hF.smooth.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.smooth.fderiv_right (by norm_num)
  have hFdd : Differentiable ℝ (fderiv ℝ F) := h1.differentiable (by norm_num)
  have hsecond (y : RenormalizedPositions 2) : ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ b 2 := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ F) y‖ := by rw [norm_iteratedFDeriv_one]
      _ = ‖iteratedFDeriv ℝ 2 F y‖ := norm_iteratedFDeriv_fderiv
      _ ≤ _ := hF.bound 2 le_rfl y
  have hb : 0 ≤ b 2 := (norm_nonneg _).trans (hsecond c)
  have hf (t : ℝ) : HasDerivAt f (f' t) t :=
    renormalizedAffineTest_hasDerivAt F hFd c d t
  have hf' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have hp := hFdd (c + t • d) |>.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add c)
    simpa [f', f'', Function.comp_def] using hp.clm_apply (hasDerivAt_const t d)
  have hbound (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖f'' t‖ ≤ b 2 * ‖d‖ ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ F) (c + t • d) d‖ * ‖d‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (c + t • d)‖ * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (b 2 * ‖d‖) * ‖d‖ := by gcongr; exact hsecond _
      _ = _ := by ring
  have hh := renormalizedCoupledPath_second_gain f f' f''
    (mul_nonneg hb (sq_nonneg _)) hf hf' hbound
  rw [renormalizedTestRemainder, renormalizedTestLocalization, if_pos hα,
    renormalizedTaylorPath_deriv F hFd x]
  simpa [f, f', c, d, sub_add_eq_sub_sub] using hh

/-- The first-jet budget supplies the quartic Taylor gain on all four
label permutations and on the entire coupled test. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuarticRemainder_firstBudget
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (F : RenormalizedTest 4) (b : ℕ → ℝ)
    (hF : RenormalizedMixedTestBudget 1 b F) (x : RenormalizedPositions 4) :
    ‖renormalizedTestRemainder 4 α F x‖ ≤ b 1 * ‖x - renormalizedCollapsed x‖ := by
  apply renormalizedCoupledTest_quartic_gain α hα F
    (hF.smooth.differentiable (by norm_num)) x
  intro t _
  exact (hF.value_fderiv le_rfl _).2

end TiltedIsing.Impl.RG
