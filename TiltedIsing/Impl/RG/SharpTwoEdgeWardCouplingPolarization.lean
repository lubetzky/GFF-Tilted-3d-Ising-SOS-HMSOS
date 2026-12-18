-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic

/-! # Factorial polarization with independent source labels -/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.RG

variable {U V A : Type*} [Fintype U] [Fintype V] [CommRing A]

/-- Replace the coupling by the sum of its clones, leaving independent
source labels as separate variables. -/
@[expose] noncomputable def referenceUV_cloneCoupling :
    Option V → MvPowerSeries (U ⊕ V) A
  | none => ∑ i : U, X (.inl i)
  | some j => X (.inr j)

/-- Collapse the exponents of the coupling clones by summing them. -/
@[expose] noncomputable def referenceUV_collapseCoupling (e : U ⊕ V →₀ ℕ) :
    Option V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun
    | none => ∑ i : U, e (.inl i)
    | some j => e (.inr j))

@[simp] theorem referenceUV_collapseCoupling_none (e : U ⊕ V →₀ ℕ) :
    referenceUV_collapseCoupling e none = ∑ i : U, e (.inl i) :=
  rfl

@[simp] theorem referenceUV_collapseCoupling_some (e : U ⊕ V →₀ ℕ) (j : V) :
    referenceUV_collapseCoupling e (some j) = e (.inr j) :=
  rfl

theorem referenceUV_cloneCoupling_hasSubst :
    HasSubst (referenceUV_cloneCoupling (U := U) (V := V) (A := A)) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [referenceUV_cloneCoupling]

private theorem coeff_cloneMonomial (e : U ⊕ V →₀ ℕ) (d : Option V →₀ ℕ) :
    coeff (R := A) e (d.prod fun i n => (referenceUV_cloneCoupling i)^n) =
      if d = referenceUV_collapseCoupling e then
        (Nat.multinomial Finset.univ (fun i : U => e (.inl i)) : A) else 0 := by
  classical
  let f (i : U) := e (.inl i)
  let B (k : U → ℕ) : U ⊕ V →₀ ℕ :=
    (∑ i : U, Finsupp.single (Sum.inl i) (k i)) +
      ∑ j : V, Finsupp.single (Sum.inr j) (d (some j))
  have hB₁ (k : U → ℕ) (i : U) : B k (.inl i) = k i := by
    simp [B, Finsupp.single_apply]
  have hB₂ (k : U → ℕ) (j : V) : B k (.inr j) = d (some j) := by
    simp [B, Finsupp.single_apply]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [referenceUV_cloneCoupling]
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul, map_sum]
  have he (k : U → ℕ) :
      coeff (R := A) e
        (((Nat.multinomial Finset.univ k : ℕ) : MvPowerSeries (U ⊕ V) A) *
          (∏ i : U, X (.inl i)^k i) * ∏ j : V, X (.inr j)^d (some j)) =
        if e = B k then (Nat.multinomial Finset.univ k : A) else 0 := by
    simp only [X_pow_eq, prod_monomial, Finset.prod_const_one,
      ← map_natCast (C (σ := U ⊕ V) (R := A)) (Nat.multinomial Finset.univ k),
      ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one, coeff_monomial, B]
  simp only [he]
  by_cases hd : d = referenceUV_collapseCoupling e
  · have hmem : f ∈ Finset.piAntidiag (Finset.univ : Finset U) (d none) :=
      Finset.mem_piAntidiag.mpr ⟨by simp [f, hd], by simp⟩
    have hEq : e = B f := by
      ext i
      cases i with
      | inl i => rw [hB₁]
      | inr j => simp [hB₂, hd]
    rw [ite_eq_left hd, Finset.sum_eq_single_of_mem f hmem]
    · rw [ite_eq_left hEq]
    · intro k _ hk
      apply ite_eq_right
      intro H
      apply hk
      funext i
      exact (hB₁ k i).symm.trans (congrArg (fun x : U ⊕ V →₀ ℕ => x (.inl i)) H).symm
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro k hk
    apply ite_eq_right
    intro H
    apply hd
    ext i
    cases i with
    | none =>
      rw [referenceUV_collapseCoupling_none, H]
      simp only [hB₁]
      exact (Finset.mem_piAntidiag.mp hk).1.symm
    | some j =>
      rw [referenceUV_collapseCoupling_some, H, hB₂]

/-- At any multi-index, separating the clones reads the collapsed
coefficient with the multinomial multiplicity of the coupling labels. -/
theorem referenceUV_coeff_subst_cloneCoupling (Z : MvPowerSeries (Option V) A)
    (e : U ⊕ V →₀ ℕ) :
    coeff e (subst referenceUV_cloneCoupling Z) =
      (Nat.multinomial Finset.univ (fun i : U => e (.inl i)) : A) *
        coeff (referenceUV_collapseCoupling e) Z := by
  classical
  rw [coeff_subst (referenceUV_cloneCoupling_hasSubst (U := U) (V := V) (A := A))]
  simp only [coeff_cloneMonomial]
  rw [finsum_eq_single _ (referenceUV_collapseCoupling e)]
  · simp [smul_eq_mul, mul_comm]
  · intro d hd
    rw [ite_eq_right hd, smul_zero]

/-- At square-free labels the multiplicity is exactly the factorial of
the number of occupied coupling clones. -/
theorem referenceUV_coeff_subst_cloneCoupling_labelIndex
    (Z : MvPowerSeries (Option V) A) (S : Finset (U ⊕ V)) :
    let e := referenceUV_labelIndex S
    coeff e (subst referenceUV_cloneCoupling Z) =
      (((S.toLeft.card).factorial : ℕ) : A) * coeff (referenceUV_collapseCoupling e) Z := by
  classical
  intro e
  rw [referenceUV_coeff_subst_cloneCoupling]
  have h : (fun i : U => e (.inl i)) = fun i => if i ∈ S.toLeft then 1 else 0 := by
    funext i
    simp [e]
  rw [h, Nat.multinomial]
  have hf : (∑ i : U, (if i ∈ S.toLeft then 1 else 0)) = S.toLeft.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg Finset.card (show (Finset.univ.filter (fun i : U => i ∈ S.toLeft)) = S.toLeft by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [hf]
  have hp : (∏ i : U, (if i ∈ S.toLeft then 1 else 0).factorial) = 1 :=
    Finset.prod_eq_one fun i _ => by split_ifs <;> rfl
  rw [hp, Nat.div_one]

/-- Polarization also respects the formal logarithm. Both coefficients
are computed in the same finite Taylor polynomial. -/
theorem referenceUV_coeff_subst_cloneCoupling_log [Algebra ℂ A] [Algebra ℚ A]
    [IsScalarTower ℚ ℂ A] (Z : MvPowerSeries (Option V) A) (hZ : Z.constantCoeff = 1)
    (e : U ⊕ V →₀ ℕ) :
    coeff e (referenceUV_formalSourceLog (subst referenceUV_cloneCoupling Z)) =
      (Nat.multinomial Finset.univ (fun i : U => e (.inl i)) : A) *
        coeff (referenceUV_collapseCoupling e) (referenceUV_formalSourceLog Z) := by
  let a := referenceUV_cloneCoupling (U := U) (V := V) (A := A)
  let H := referenceUV_cloneCoupling_hasSubst (U := U) (V := V) (A := A)
  have hz : (subst a Z).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (subst referenceUV_cloneCoupling Z) = 1
    rw [referenceUV_coeff_subst_cloneCoupling]
    have h0 : referenceUV_collapseCoupling (0 : U ⊕ V →₀ ℕ) = 0 := by ext i; cases i <;> simp
    simp [h0, Nat.multinomial, coeff_zero_eq_constantCoeff_apply, hZ]
  have hdeg : (referenceUV_collapseCoupling e).degree = e.degree := by
    simp [Finsupp.degree_eq_sum, Fintype.sum_option, Fintype.sum_sum_type]
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ hz _ e.degree le_rfl,
    referenceUV_formalSourceLog_coeff_eq_finiteLog _ hZ _ e.degree hdeg.le,
    ← referenceUV_coeff_subst_cloneCoupling]
  congr 1
  change referenceUV_finiteLog _ (subst a Z - 1) = subst a (referenceUV_finiteLog _ (Z - 1))
  let φ := substAlgHom (R := A) (S := A) H
  rw [← substAlgHom_apply H, ← substAlgHom_apply H]
  change referenceUV_finiteLog _ (φ Z - 1) = φ (referenceUV_finiteLog _ (Z - 1))
  simp only [referenceUV_finiteLog, map_sum, ← map_one φ, ← map_sub, ← map_pow]
  exact Finset.sum_congr rfl fun i _ => (AlgHom.map_smul_of_tower φ _ _).symm

end TiltedIsing.Impl.RG
