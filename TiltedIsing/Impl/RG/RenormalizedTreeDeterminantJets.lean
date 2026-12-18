-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeMarkedGram
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

/-!
# Actual iterated determinant derivatives in coupled Taylor tests

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Repeated child R operators can differentiate the same
residual determinant more than once. The column jet below records every
choice of differentiated column, including repetitions. The derivative
identity is proved for the actual determinant; it is not an independently
assigned determinant-bound array. Gram vectors are needed only at order
zero, so no differentiability of a chosen Gram factorization is assumed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Matrix whose j-th column carries its own derivative order. -/
@[expose] def renormalizedColumnJet {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (order : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => A (order j) i j

/-- Ordered column choices in repeated Leibniz differentiation. The
recursion retains their multiplicities, rather than selecting distinct
columns only (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedDeterminantJet {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℕ) → ℕ → ℂ
  | order, 0 => (renormalizedColumnJet A order).det
  | order, r + 1 => ∑ j, renormalizedDeterminantJet A
      (Function.update order j (order j + 1)) r

/-- Each step of the column-jet recursion is the derivative of the
previous step, for every initial assignment of column derivatives. -/
theorem renormalizedDeterminantJet_hasDerivAt {n : ℕ}
    (A : ℕ → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ k t i j, HasDerivAt (fun u => A k u i j) (A (k + 1) t i j) t)
    (order : Fin n → ℕ) (r : ℕ) (t : ℝ) :
    HasDerivAt (fun u => renormalizedDeterminantJet (fun k => A k u) order r)
      (renormalizedDeterminantJet (fun k => A k t) order (r + 1)) t := by
  induction r generalizing order with
  | zero =>
      have hd := shortMemoryDeterminant_hasDerivAt
        (fun u => renormalizedColumnJet (fun k => A k u) order)
        (fun i j => A (order j + 1) t i j) t (fun i j => hA (order j) t i j)
      convert hd using 1
      · rfl
      · unfold renormalizedDeterminantJet shortMemoryDeterminantVariation
        apply Finset.sum_congr rfl
        intro j _
        apply congrArg Matrix.det
        funext i l
        by_cases hlj : l = j
        · subst l
          simp [renormalizedColumnJet]
        · simp [renormalizedColumnJet, hlj]
  | succ r ih =>
      exact HasDerivAt.fun_sum (fun j _ => ih (Function.update order j (order j + 1)))

/-- The recursive column expression is the actual iterated derivative
of the original determinant, including the empty determinant. -/
theorem renormalizedDeterminantJet_eq_iteratedDeriv {n : ℕ}
    (A : ℕ → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ k t i j, HasDerivAt (fun u => A k u i j) (A (k + 1) t i j) t)
    (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun u => (A 0 u).det) t =
      renormalizedDeterminantJet (fun k => A k t) (fun _ => 0) r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv r (fun u => (A 0 u).det) =
          fun u => renormalizedDeterminantJet (fun k => A k u) (fun _ => 0) r :=
        funext ih
      rw [he]
      exact (renormalizedDeterminantJet_hasDerivAt A hA (fun _ => 0) r t).deriv

/-- Total derivative count rises by exactly one at each column mark. -/
theorem renormalizedColumnOrder_sum_update {n : ℕ}
    (order : Fin n → ℕ) (j : Fin n) :
    (∑ l, Function.update order j (order j + 1) l) = (∑ l, order l) + 1 := by
  classical
  have h := Finset.sum_update_of_mem (Finset.mem_univ j) order (order j + 1)
  have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) order (Finset.mem_univ j)
  rw [h]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

/-- Extract the shell scale from every differentiated entry. A mark on
the same column several times still contributes precisely one scale
factor per derivative, not per distinct column. -/
theorem renormalizedDeterminantJet_scale {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (order : Fin n → ℕ) (r : ℕ) :
    renormalizedDeterminantJet (fun k i j => z ^ k * A k i j) order r =
      z ^ ((∑ j, order j) + r) * renormalizedDeterminantJet A order r := by
  induction r generalizing order with
  | zero =>
      simp only [renormalizedDeterminantJet, Nat.add_zero]
      change (Matrix.of (fun i j => z ^ order j * renormalizedColumnJet A order i j)).det = _
      rw [Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]
  | succ r ih =>
      simp only [renormalizedDeterminantJet]
      simp_rw [ih, renormalizedColumnOrder_sum_update]
      have he : (∑ j, order j) + 1 + r = (∑ j, order j) + (r + 1) := by omega
      rw [he, Finset.mul_sum]

/-- Polynomial determinant cost with only entrywise derivative inputs
and a Gram bound for the undifferentiated matrix. For r fixed the degree
loss is polynomial, and never the factorial of the unmarked degree. -/
theorem renormalizedDeterminantJet_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b) (d : ℕ)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A 0 i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ d → ∀ i j, ‖A k i j‖ ≤ b)
    (r : ℕ) (order : Fin n → ℕ) (horder : (∑ j, order j) + r ≤ d) :
    ‖renormalizedDeterminantJet A order r‖ ≤
      (n : ℝ) ^ r * ((n : ℝ) * b) ^ d := by
  have hnb : 1 ≤ (n : ℝ) * b := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  induction r generalizing order with
  | zero =>
      let S := Finset.univ.filter (fun j => order j ≠ 0)
      have hcard : S.card ≤ ∑ j, order j := by
        calc
          S.card = ∑ _j ∈ S, 1 := by simp
          _ ≤ ∑ j ∈ S, order j := by
            apply Finset.sum_le_sum
            intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            omega
          _ ≤ ∑ j, order j := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have hmarked (i j : Fin n) (hj : j ∈ S) :
          ‖renormalizedColumnJet A order i j‖ ≤ b := by
        have hp : 0 < order j := Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2
        have ho : order j ≤ d := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans (by simpa using horder)
        exact hentry _ hp ho i j
      have hgram (i j : Fin n) (hj : j ∉ S) :
          renormalizedColumnJet A order i j = inner ℂ (left i) (right j) := by
        have hz : order j = 0 := by simpa [S] using hj
        simpa [renormalizedColumnJet, hz] using hzero i j
      have hdet := renormalizedMarkedGram_polynomial_bound n
        (renormalizedColumnJet A order) left right S b (by linarith) hl hr hmarked hgram
      change ‖(renormalizedColumnJet A order).det‖ ≤ _
      simp only [pow_zero, one_mul]
      apply hdet.trans
      rw [← mul_pow]
      exact pow_le_pow_right₀ hnb (hcard.trans (by simpa using horder))
  | succ r ih =>
      change ‖∑ j, renormalizedDeterminantJet A
        (Function.update order j (order j + 1)) r‖ ≤ _
      calc
        _ ≤ ∑ j, ‖renormalizedDeterminantJet A
            (Function.update order j (order j + 1)) r‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, (n : ℝ) ^ r * ((n : ℝ) * b) ^ d := by
          apply Finset.sum_le_sum
          intro j _
          apply ih
          rw [renormalizedColumnOrder_sum_update]
          omega
        _ = _ := by simp [pow_succ]; ring

/-- Bound an actual iterated derivative, with its full shell-scale gain.
Only the zero-order Gram representation and entrywise normalized
derivatives through order r enter the assumptions. All column choices and
their multiplicities are conclusions of Leibniz differentiation. -/
theorem renormalizedDeterminant_iteratedDeriv_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : ℕ → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ) (hs : 0 ≤ s)
    (hA : ∀ k t i j, HasDerivAt (fun u => (s : ℂ) ^ k * A k u i j)
      ((s : ℂ) ^ (k + 1) * A (k + 1) t i j) t)
    (r : ℕ) (t : ℝ) (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A 0 t i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ r → ∀ i j, ‖A k t i j‖ ≤ b) :
    ‖iteratedDeriv r (fun u => (A 0 u).det) t‖ ≤
      s ^ r * ((n : ℝ) ^ r * ((n : ℝ) * b) ^ r) := by
  have he := renormalizedDeterminantJet_eq_iteratedDeriv
    (fun k u i j => (s : ℂ) ^ k * A k u i j) hA r t
  simp only [pow_zero, one_mul] at he
  rw [he, renormalizedDeterminantJet_scale]
  simp only [Finset.sum_const_zero, Nat.zero_add, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs _)
  exact renormalizedDeterminantJet_bound n hn (fun k => A k t) left right b hb r
    hl hr hzero hentry r (fun _ => 0) (by simp)

end TiltedIsing.Impl.RG
