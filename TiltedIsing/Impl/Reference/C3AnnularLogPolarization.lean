-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardCouplingPolarization
public import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import Mathlib.Tactic

/-! # Polarizing the coupling while keeping the two density labels distinct -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem exponentialPartition_constant {V R A : Type*} [Fintype V]
    [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    (E : R →ₗ[ℂ] A) (hE : E 1 = 1) (X : V → R) :
    (referenceUV_exponentialPartition E X).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [referenceUV_exponentialPartition, coeff_apply, hE]

private theorem exponentialPartition_clone_squarefree {U V R A : Type*}
    [Fintype U] [Fintype V] [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    (E : R →ₗ[ℂ] A) (X : Option V → R) (S : Finset (U ⊕ V)) :
    let Y := Sum.elim (fun _ : U => X none) (fun i : V => X (some i))
    coeff (referenceUV_labelIndex S)
        (subst referenceUV_cloneCoupling (referenceUV_exponentialPartition E X)) =
      coeff (referenceUV_labelIndex S) (referenceUV_exponentialPartition E Y) := by
  classical
  intro Y
  rw [referenceUV_coeff_subst_cloneCoupling_labelIndex]
  let e := referenceUV_labelIndex S
  let b := referenceUV_collapseCoupling e
  have hb : b none = S.toLeft.card := by
    rw [referenceUV_collapseCoupling_none]
    simp only [e, referenceUV_labelIndex_apply, ← Finset.mem_toLeft]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext i; simp)
  have hs (i : V) : b (some i) = e (.inr i) := rfl
  have he (i : U ⊕ V) : (e i).factorial = 1 := by
    by_cases hi : i ∈ S <;> simp [e, hi]
  have hl : (∏ i : U, X none ^ e (.inl i)) = X none ^ b none := by
    rw [Finset.prod_pow_eq_pow_sum, referenceUV_collapseCoupling_none]
  change (((S.toLeft.card.factorial : ℕ) : A) : A) *
      coeff b (referenceUV_exponentialPartition E X) =
    coeff e (referenceUV_exponentialPartition E Y)
  rw [show (((S.toLeft.card.factorial : ℕ) : A) : A) * coeff b (referenceUV_exponentialPartition E X) =
    (S.toLeft.card.factorial : ℂ) • coeff b (referenceUV_exponentialPartition E X) by
      simp [Algebra.smul_def]]
  simp only [referenceUV_exponentialPartition, coeff_apply, ← map_smul]
  congr 1
  simp only [Fintype.prod_option, Fintype.prod_sum_type, he, Nat.cast_one,
    inv_one, one_smul, Y, Sum.elim_inl, Sum.elim_inr, hl, hs]
  rw [smul_mul_assoc, smul_smul, hb, mul_inv_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private theorem exponentialPartition_coeff_squarefree {V R A : Type*} [Fintype V]
    [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    (E : R →ₗ[ℂ] A) (X : V → R) (S : Finset V) :
    coeff (referenceUV_labelIndex S) (referenceUV_exponentialPartition E X) =
      E (∏ i ∈ S, X i) := by
  classical
  simp only [referenceUV_exponentialPartition, coeff_apply]
  congr 1
  calc
    _ = ∏ i ∈ (Finset.univ : Finset V), (if i ∈ S then X i else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The full labelled logarithm coefficient with `r` interaction copies
is `r!` times the coefficient with a single coupling and two separate
density labels. The moment functional may take values in an even
exterior algebra, so this identity includes every surviving field word. -/
theorem packet7C3_exponentialPartition_log_twoMarks {R A : Type*}
    [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (E : R →ₗ[ℂ] A) (hE : E 1 = 1) (X : Option (Fin 2) → R) (r : ℕ) :
    let Y := Sum.elim (fun _ : Fin r => X none) (fun i : Fin 2 => X (some i))
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
    (r.factorial : ℂ) • coeff a (referenceUV_formalSourceLog (referenceUV_exponentialPartition E X)) =
      coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin r ⊕ Fin 2)))
        (referenceUV_finiteLog (r+2)
          (referenceUV_labeledIncrement (fun S => E (∏ i ∈ S, Y i)))) := by
  classical
  intro Y a
  let Z := referenceUV_exponentialPartition E X
  let W := referenceUV_exponentialPartition E Y
  let e := referenceUV_labelIndex (Finset.univ : Finset (Fin r ⊕ Fin 2))
  have ha : referenceUV_collapseCoupling e = a := by
    ext i
    cases i with
    | none => simp [a, e]
    | some j => fin_cases j <;> simp [a, e]
  have hZ : Z.constantCoeff = 1 := exponentialPartition_constant E hE X
  have hW : W.constantCoeff = 1 := exponentialPartition_constant E hE Y
  have hclone (S : Finset (Fin r ⊕ Fin 2)) :
      coeff (referenceUV_labelIndex S) (subst referenceUV_cloneCoupling Z) =
        coeff (referenceUV_labelIndex S) W :=
    exponentialPartition_clone_squarefree E X S
  have hcz : (subst (referenceUV_cloneCoupling (U := Fin r) (A := A)) Z).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have hz : referenceUV_labelIndex (∅ : Finset (Fin r ⊕ Fin 2)) = 0 := by ext i; simp
    rw [← hz, hclone, hz, coeff_zero_eq_constantCoeff_apply, hW]
  have he : e.degree = r+2 := by simp [e, Finsupp.degree_eq_sum]
  have hfac : Nat.multinomial Finset.univ (fun i : Fin r => e (Sum.inl i)) = r.factorial := by
    simp [e, Nat.multinomial]
  have h := referenceUV_coeff_subst_cloneCoupling_log Z hZ e
  rw [hfac, ha, referenceUV_formalSourceLog_coeff_eq_finiteLog _ hcz _ _ he.le] at h
  change (r.factorial : ℂ) • coeff a (referenceUV_formalSourceLog Z) = _
  rw [Algebra.smul_def, map_natCast, ← h]
  refine referenceUV_finiteLog_congr_squarefree _ _ _ ?_
  intro S
  rw [map_sub, hclone, exponentialPartition_coeff_squarefree,
    referenceUV_labeledIncrement_coeff, coeff_one]
  have hz : referenceUV_labelIndex S = 0 ↔ S = ∅ := by
    rw [← Finsupp.support_eq_empty, referenceUV_labelIndex_support]
  by_cases hS : S = ∅
  · have hzero : referenceUV_labelIndex (∅ : Finset (Fin r ⊕ Fin 2)) = 0 := by ext i; simp
    simp [hS, hzero, hE]
  · simp [hS, hz]

/-- Use an even embedding of the bare polynomials to form the
Gaussian expectation with all surviving field degrees. -/
@[expose] noncomputable def packet7C3EvenExpectation {R : Type*} [CommRing R] [Algebra ℂ R]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (F : R →ₐ[ℂ] GaussianExternalAlgebra n d)
    (hF : ∀ a, parityMap _ (F a) = F a) : R →ₗ[ℂ] Algebra.even d where
  toFun a := ⟨externalCovarianceFunctional C (F a),
    externalCovarianceFunctional_even C (F a) (hF a)⟩
  map_add' a b := Subtype.ext (by simp only [map_add, Subalgebra.coe_add])
  map_smul' c a := Subtype.ext (by simp only [map_smul, RingHom.id_apply, Subalgebra.coe_smul])

private theorem evenExpectation_one {R : Type*} [CommRing R] [Algebra ℂ R]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (F : R →ₐ[ℂ] GaussianExternalAlgebra n d)
    (hF : ∀ a, parityMap _ (F a) = F a) :
    packet7C3EvenExpectation C F hF 1 = 1 := by
  apply Subtype.ext
  change externalCovarianceFunctional C (F 1) = 1
  rw [map_one]
  have h := gaussianOccurrenceLift_jointMoment C (fun _ : Fin 0 => F 1) (∅ : Finset (Fin 0))
  rw [gaussianJointMoment_empty] at h
  simpa using h.symm

/-- The formal mixed readout of the same Gaussian moments is the signed
Wick cumulant with precisely the coupling factorial. -/
theorem packet7C3_exponentialPartition_log_twoMarks_eq_cumulant
    {R : Type*} [CommRing R] [Algebra ℂ R] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (F : R →ₐ[ℂ] GaussianExternalAlgebra n d)
    (hF : ∀ a, parityMap _ (F a) = F a) (X : Option (Fin 2) → R) (r : ℕ) :
    let Z := referenceUV_exponentialPartition (packet7C3EvenExpectation C F hF) X
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
    (coeff a (referenceUV_formalSourceLog Z)).val =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
        (fun i : Fin (r+2) => F (Fin.addCases (fun _ : Fin r => X none)
          (fun j : Fin 2 => X (some j)) i)) := by
  classical
  intro Z a
  let Y : Fin r ⊕ Fin 2 → R := Sum.elim (fun _ => X none) (fun j => X (some j))
  let e : Fin r ⊕ Fin 2 ≃ Fin (r+2) := finSumFinEquiv
  let labelOrder : LinearOrder (Fin r ⊕ Fin 2) := LinearOrder.lift' e e.injective
  letI labelLE : LE (Fin r ⊕ Fin 2) := labelOrder.toLE
  let P := packet7C3EvenExpectation C F hF
  have h := packet7C3_exponentialPartition_log_twoMarks P (evenExpectation_one C F hF) X r
  have hM (S : Finset (Fin r ⊕ Fin 2)) :
      P (∏ i ∈ S, Y i) = referenceUV_evenGaussianMoment C (F ∘ Y) (fun i => hF (Y i)) S := by
    apply Subtype.ext
    change externalCovarianceFunctional C (F (∏ i ∈ S, Y i)) =
      externalCovarianceFunctional C ((S.sort (fun i j : Fin r ⊕ Fin 2 => i ≤ j)).map (F ∘ Y)).prod
    rw [← List.map_map, ← map_list_prod, ← List.prod_toFinset Y (S.sort_nodup (fun i j : Fin r ⊕ Fin 2 => i ≤ j)),
      Finset.sort_toFinset]
  change (r.factorial : ℂ) • coeff a (referenceUV_formalSourceLog Z) =
    coeff _ (referenceUV_finiteLog (r+2)
      (referenceUV_labeledIncrement (fun S => P (∏ i ∈ S, Y i)))) at h
  simp_rw [hM] at h
  have hc := congrArg Subtype.val h
  rw [Subalgebra.coe_smul] at hc
  have hlabel : (Fintype.card (Fin r ⊕ Fin 2)) = r+2 := by simp
  rw [← hlabel, ← referenceUV_gaussianLogCoefficient,
    referenceUV_gaussianLogCoefficient_eq_cumulant] at hc
  have hComm (i j : Fin r ⊕ Fin 2) : Commute ((F ∘ Y) i) ((F ∘ Y) j) :=
    (Commute.all (Y i) (Y j)).map F
  have hE := referenceUV_gaussianCovarianceJointCumulant_equiv C (F ∘ Y) hComm e.symm
  have hX : (fun i : Fin (r+2) => F (Fin.addCases (fun _ : Fin r => X none)
      (fun j : Fin 2 => X (some j)) i)) = (F ∘ Y) ∘ e.symm := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Y, e]
    · intro j
      simp [Y, e]
  rw [hX, hE, ← hc, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)),
    one_smul]

end TiltedIsing.Impl.Reference
