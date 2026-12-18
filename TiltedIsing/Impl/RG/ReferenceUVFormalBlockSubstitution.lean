-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceRestriction
import Mathlib.Tactic

/-! # Inserting the joint monomial of each occupied incoming block

Independent variables record the incoming blocks before integrating
a shell. Substituting the monomial of the corresponding bare labels
keeps exactly the disjoint blocks at a square-free output.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The output index of a product of auxiliary block variables. -/
@[expose] noncomputable def referenceUV_blockIndex {I V : Type*}
    (a : I → V →₀ ℕ) (b : I →₀ ℕ) : V →₀ ℕ :=
  b.sum fun i n => n • a i

/-- Replace each auxiliary label by the monomial of its bare labels. -/
@[expose] noncomputable def referenceUV_blockMonomial {I V A : Type*} [CommRing A]
    (a : I → V →₀ ℕ) (i : I) : MvPowerSeries V A :=
  monomial (a i) 1

private theorem blockMonomial_constantCoeff {I V A : Type*} [CommRing A]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (i : I) :
    (referenceUV_blockMonomial (A := A) a i).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, referenceUV_blockMonomial, coeff_monomial_ne (ha i).symm]

private theorem blockMonomial_hasSubst {I V A : Type*} [Finite I] [CommRing A]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) :
    HasSubst (referenceUV_blockMonomial (A := A) a) :=
  hasSubst_of_constantCoeff_zero (blockMonomial_constantCoeff a ha)

private theorem prod_blockMonomial {I V A : Type*} [CommRing A]
    (a : I → V →₀ ℕ) (b : I →₀ ℕ) :
    (b.prod fun i n => referenceUV_blockMonomial (A := A) a i ^ n) =
      monomial (referenceUV_blockIndex a b) 1 := by
  unfold Finsupp.prod referenceUV_blockMonomial referenceUV_blockIndex Finsupp.sum
  simp only [monomial_pow, one_pow, prod_monomial, Finset.prod_const_one]

/-- Block substitution collects exactly the coefficients with the
prescribed joint multi-index, with multiplicity one for each auxiliary
index. -/
theorem referenceUV_coeff_blockSubst {I V A : Type*} [Finite I] [CommRing A]
    [DecidableEq V]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (F : MvPowerSeries I A) (d : V →₀ ℕ) :
    coeff d (MvPowerSeries.subst (referenceUV_blockMonomial a) F) =
      ∑ᶠ b, if d = referenceUV_blockIndex a b then coeff b F else 0 := by
  rw [coeff_subst (blockMonomial_hasSubst a ha)]
  simp only [prod_blockMonomial, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- An additive expectation commutes with substitution of the block
monomials. There is no multiplicativity assumption on the expectation. -/
theorem referenceUV_blockSubst_multivariateSeriesMap {I V A B : Type*}
    [Finite I] [CommRing A] [CommRing B]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (E : A →+ B) (F : MvPowerSeries I A) :
    MvPowerSeries.subst (referenceUV_blockMonomial a) (referenceUV_multivariateSeriesMap E F) =
      referenceUV_multivariateSeriesMap E (MvPowerSeries.subst (referenceUV_blockMonomial a) F) := by
  classical
  apply MvPowerSeries.ext
  intro d
  change coeff d (MvPowerSeries.subst (referenceUV_blockMonomial a)
    (referenceUV_multivariateSeriesMap E F)) = E (coeff d (MvPowerSeries.subst (referenceUV_blockMonomial a) F))
  rw [referenceUV_coeff_blockSubst a ha, referenceUV_coeff_blockSubst a ha]
  have hf := coeff_subst_finite (blockMonomial_hasSubst (A := A) a ha) F d
  simp only [prod_blockMonomial, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hf
  rw [E.map_finsum hf]
  apply congrArg finsum
  funext b
  split_ifs <;> simp [referenceUV_multivariateSeriesMap, coeff_apply]

/-- Block substitution passes through the full formal shell operation.
Equivalently, the auxiliary block labels can be eliminated after taking
the logarithm and the expectation. -/
theorem referenceUV_formalSourceShellStep_blockSubst {I V A B : Type*}
    [Finite I] [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (E : A →+ B) (hE : E 1 = 1)
    (F : MvPowerSeries I A) (hF : F.constantCoeff = 0) :
    MvPowerSeries.subst (referenceUV_blockMonomial a) (referenceUV_formalSourceShellStep E F) =
      referenceUV_formalSourceShellStep E (MvPowerSeries.subst (referenceUV_blockMonomial a) F) := by
  let aA := referenceUV_blockMonomial (A := A) a
  let aB := referenceUV_blockMonomial (A := B) a
  have hA := blockMonomial_hasSubst (A := A) a ha
  have hB := blockMonomial_hasSubst (A := B) a ha
  have hExp : MvPowerSeries.subst aA (referenceUV_formalSourceExp F) =
      referenceUV_formalSourceExp (MvPowerSeries.subst aA F) := by
    unfold referenceUV_formalSourceExp
    exact MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hF).const hA _
  let Z := referenceUV_multivariateSeriesMap E (referenceUV_formalSourceExp F)
  have hconst : Z.constantCoeff = 1 := by
    change E ((PowerSeries.exp A).subst F).constantCoeff = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF, PowerSeries.constantCoeff_exp, map_one, hE]
  have hZ : (Z-1).constantCoeff = 0 := by simp [hconst]
  have hLog : MvPowerSeries.subst aB (referenceUV_formalSourceLog Z) =
      referenceUV_formalSourceLog (MvPowerSeries.subst aB Z) := by
    unfold referenceUV_formalSourceLog
    rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero hZ).const hB,
      PowerSeries.subst_def,
      MvPowerSeries.subst_sub hB, ← MvPowerSeries.coe_substAlgHom hB, map_one]
  change MvPowerSeries.subst aB (referenceUV_formalSourceLog Z) =
    referenceUV_formalSourceLog (referenceUV_multivariateSeriesMap E
      (referenceUV_formalSourceExp (MvPowerSeries.subst aA F)))
  rw [hLog]
  apply congrArg referenceUV_formalSourceLog
  exact (referenceUV_blockSubst_multivariateSeriesMap a ha E _).trans
    (congrArg (referenceUV_multivariateSeriesMap E) hExp)

/-- At a square-free output each contributing auxiliary block variable
occurs once. Every nonempty block carries at least one bare label. -/
theorem referenceUV_blockIndex_auxiliary_squarefree {I V : Type*}
    [Fintype I] [Fintype V] (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0)
    (b : I →₀ ℕ) (h : referenceUV_blockIndex a b ≤ referenceUV_labelIndex Finset.univ) :
    referenceUV_labelIndex b.support = b := by
  classical
  apply referenceUV_labelIndex_support_of_le
  intro i
  simp only [referenceUV_labelIndex_apply, Finset.mem_univ, ite_true]
  by_cases hi : i ∈ b.support
  · obtain ⟨k, hk⟩ : ∃ k, a i k ≠ 0 := by
      by_contra! he
      exact ha i (Finsupp.ext he)
    have ht : (b i) * (a i k) ≤ referenceUV_blockIndex a b k := by
      simp only [referenceUV_blockIndex, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
      exact Finset.single_le_sum (f := fun l => b l * a l k) (fun _ _ => Nat.zero_le _) hi
    have hm := h k
    simp only [referenceUV_labelIndex_apply, Finset.mem_univ, ite_true] at hm
    exact (Nat.le_mul_of_pos_right (b i) (Nat.pos_of_ne_zero hk)).trans (ht.trans hm)
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

end TiltedIsing.Impl.RG
