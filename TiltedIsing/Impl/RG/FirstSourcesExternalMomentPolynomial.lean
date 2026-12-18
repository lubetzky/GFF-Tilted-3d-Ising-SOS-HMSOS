-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesLabelPartitions
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-! # Moment powers retaining noncommuting external coefficients

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The carrier is the additive monoid algebra of activity
exponents with coefficients in the actual exterior algebra. Products
retain their order, including all external Grassmann signs.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Ordered distributive expansion of a power of a finite sum. No
commutativity assumption on the coefficient ring is required. -/
theorem firstSource_noncomm_sum_pow {I A : Type*} [Fintype I] [Semiring A]
    (a : I → A) (r : ℕ) :
    (∑ i, a i)^r = ∑ f : Fin r → I, (List.ofFn fun j => a (f j)).prod := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (r+1) => I)).sum_comp
      (fun f => (List.ofFn fun j => a (f j)).prod)]
    simp [Fintype.sum_prod_type,List.ofFn_succ,Fin.consEquiv]

/-- Moment polynomial with the full, potentially noncommuting external
coefficient. The activity labels commute with those coefficients. -/
noncomputable def firstSourceExternalMomentPolynomial {V A : Type*}
    [Fintype V] [Semiring A] (moment : Finset V → A) :
    AddMonoidAlgebra A (V →₀ ℕ) :=
  ∑ S : Finset V, AddMonoidAlgebra.single (firstSourceLabelDegree S) (moment S)

/-- Ordered monomial products retain the product of their coefficients
in precisely the original block order. -/
theorem firstSourceExternalMonomial_prod {V A : Type*} [Semiring A]
    {r : ℕ} (S : Fin r → Finset V) (a : Fin r → A) :
    (List.ofFn fun j => AddMonoidAlgebra.single (firstSourceLabelDegree (S j)) (a j)).prod =
      AddMonoidAlgebra.single (∑ j, firstSourceLabelDegree (S j))
        (List.ofFn a).prod := by
  classical
  induction r with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,ih,List.ofFn_succ,List.prod_cons,
      AddMonoidAlgebra.single_mul_single,Fin.sum_univ_succ]

/-- Squarefree coefficients of noncommutative moment powers are the
ordered partition sums, before extracting an external coordinate. -/
theorem firstSourceExternalMomentPolynomial_pow_coefficient {V A : Type*}
    [Fintype V] [Semiring A] (moment : Finset V → A) (r : ℕ) :
    (firstSourceExternalMomentPolynomial moment ^ r).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ f : V → Fin r, (List.ofFn fun j => moment (firstSourceLabelFibers f j)).prod := by
  classical
  rw [firstSourceExternalMomentPolynomial,firstSource_noncomm_sum_pow,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp_rw [firstSourceExternalMonomial_prod,AddMonoidAlgebra.coeff_single_apply,
    firstSourceLabelDegree_sum_eq_iff]
  calc
    _ = ∑ S : {S : Fin r → Finset V // FirstSourceLabelPartition S},
        (List.ofFn fun j => moment (S.val j)).prod := by
      rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = _ := (firstSourceLabelPartitionEquiv (V := V) (J := Fin r)).sum_comp
      (fun S => (List.ofFn fun j => moment (S.val j)).prod) |>.symm

/-- A zero empty moment removes exactly the nonsurjective assignments,
without changing any external coefficient or sign. -/
theorem firstSourceExternalMomentPolynomial_pow_coefficient_surjective {V A : Type*}
    [Fintype V] [Semiring A] (moment : Finset V → A) (hzero : moment ∅ = 0) (r : ℕ) :
    (firstSourceExternalMomentPolynomial moment ^ r).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ f : V → Fin r, if Function.Surjective f then
        (List.ofFn fun j => moment (firstSourceLabelFibers f j)).prod else 0 := by
  classical
  rw [firstSourceExternalMomentPolynomial_pow_coefficient]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hs : Function.Surjective f
  · simp only [hs,ite_true]
  · simp only [hs,ite_false]
    simp only [Function.Surjective,not_forall,not_exists] at hs
    obtain ⟨j,hj⟩ := hs
    have he : firstSourceLabelFibers f j = ∅ := by
      ext v
      simp only [firstSourceLabelFibers,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.notMem_empty,iff_false]
      exact hj v
    apply List.prod_eq_zero
    rw [List.mem_ofFn]
    exact ⟨j,he ▸ hzero⟩

end TiltedIsing.Impl.RG
