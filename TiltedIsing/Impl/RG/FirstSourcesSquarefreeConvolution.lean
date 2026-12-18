-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

/-! # Squarefree convolution and exponential factorials

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The squarefree projection is a convolution over original
label subsets. This is the combinatorial operation needed to pass from
distinct labels to the repeated-input exponential generating convention.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

theorem firstSourceLabelDegree_add_sdiff {V : Type*} (S T : Finset V) (h : T ⊆ S) :
    firstSourceLabelDegree T + firstSourceLabelDegree (S \ T) = firstSourceLabelDegree S := by
  ext v
  by_cases ht : v ∈ T
  · simp [ht,h ht]
  · simp [ht]

/-- A squarefree activity coefficient in a product splits into disjoint
subsets of the original labels, without reordering either coefficient. -/
theorem firstSourceMomentPolynomial_mul_coefficient {V B : Type*}
    [Fintype V] [Semiring B] (moment : Finset V → B)
    (P : AddMonoidAlgebra B (V →₀ ℕ)) (S : Finset V) :
    (firstSourceExternalMomentPolynomial moment * P).coeff (firstSourceLabelDegree S) =
      ∑ T ∈ S.powerset, moment T * P.coeff (firstSourceLabelDegree (S \ T)) := by
  classical
  rw [firstSourceExternalMomentPolynomial,Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  have he (T : Finset V) :
      ((AddMonoidAlgebra.single (firstSourceLabelDegree T) (moment T)) * P).coeff
        (firstSourceLabelDegree S) =
      if T ⊆ S then moment T * P.coeff (firstSourceLabelDegree (S \ T)) else 0 := by
    by_cases ht : T ⊆ S
    · rw [if_pos ht,← firstSourceLabelDegree_add_sdiff S T ht,
        AddMonoidAlgebra.coeff_single_mul_add]
    · rw [if_neg ht]
      apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
      intro d hd
      obtain ⟨v,hv,hvs⟩ := Finset.not_subset.mp ht
      have heq := congrArg (fun a : V →₀ ℕ => a v) hd
      simp [hv,hvs] at heq
  simp_rw [he]
  rw [← Finset.sum_filter]
  congr 1
  ext T
  simp

/-- Grouping a subset convolution by the size of its first block produces
the binomial factor; the complementary block keeps its original order. -/
theorem firstSource_subset_card_convolution {V B : Type*}
    [AddCommMonoid B] (S : Finset V) (a : ℕ → ℕ → B) :
    (∑ T ∈ S.powerset, a T.card (S \ T).card) =
      ∑ k ∈ Finset.range (S.card+1), S.card.choose k • a k (S.card-k) := by
  classical
  rw [Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = ∑ T ∈ S.powersetCard k, a T.card (S.card-T.card) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hT).1]
    _ = _ := Finset.sum_powersetCard k S (fun k => a k (S.card-k))

/-- The binomial label count exactly cancels the block factorials in
the exponential generating convention. -/
theorem firstSource_choose_factorial_smul {B : Type*} [AddCommGroup B] [Module ℂ B]
    (n k : ℕ) (hk : k ≤ n) (b : B) :
    n.choose k • ((k.factorial : ℂ) • (((n-k).factorial : ℂ) • b)) =
      (n.factorial : ℂ) • b := by
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul]
  congr 1
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

end TiltedIsing.Impl.RG
