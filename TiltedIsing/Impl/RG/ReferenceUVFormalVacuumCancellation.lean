-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Tactic

/-! # Vacuum normalization of the formal shell partition series

Dividing out the vacuum partition series
subtracts its logarithm, coefficient by coefficient.
-/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.RG

private theorem formalSourceLog_constantCoeff {V A : Type*} [CommRing A] [Algebra ℚ A]
    (Z : MvPowerSeries V A) (hZ : Z.constantCoeff = 1) :
    (referenceUV_formalSourceLog Z).constantCoeff = 0 := by
  have h : (Z - 1).constantCoeff = 0 := by simp [hZ]
  rw [referenceUV_formalSourceLog, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h]
  simp

/-- Formal moment–cumulant inversion turns a product of normalized
partition series into the sum of the connected series. -/
theorem referenceUV_formalSourceLog_mul {V A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A] [HasUniqueDiv A]
    (Z U : (MvPowerSeries V A)ˣ)
    (hZ : (Z : MvPowerSeries V A).constantCoeff = 1)
    (hU : (U : MvPowerSeries V A).constantCoeff = 1) :
    referenceUV_formalSourceLog (↑(Z * U) : MvPowerSeries V A) =
      referenceUV_formalSourceLog (Z : MvPowerSeries V A) +
        referenceUV_formalSourceLog (U : MvPowerSeries V A) := by
  have hZU : (↑(Z * U) : MvPowerSeries V A).constantCoeff = 1 := by simp [hZ, hU]
  apply pderiv.ext
  · intro i
    rw [map_add, referenceUV_pderiv_formalSourceLog (Z * U) hZU,
      referenceUV_pderiv_formalSourceLog Z hZ, referenceUV_pderiv_formalSourceLog U hU]
    simp only [referenceUV_logDerivative, mul_inv_rev, Units.val_mul, Derivation.leibniz,
      smul_eq_mul, mul_add]
    calc
      _ = ((↑U⁻¹ : MvPowerSeries V A) * U) * (↑Z⁻¹ * pderiv i (Z : MvPowerSeries V A)) +
          ((↑Z⁻¹ : MvPowerSeries V A) * Z) * (↑U⁻¹ * pderiv i (U : MvPowerSeries V A)) := by ring
      _ = _ := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul]
  · rw [map_add, formalSourceLog_constantCoeff _ hZU, formalSourceLog_constantCoeff _ hZ,
      formalSourceLog_constantCoeff _ hU, add_zero]

/-- If the full partition series factors into an action partition
series and a vacuum factor, its normalized logarithm keeps exactly
the connected action. This also applies at each finite joint order
via `referenceUV_formalSourceLog_coeff_eq_finiteLog`. -/
theorem referenceUV_formalSourceLog_sub_vacuum {V A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A] [HasUniqueDiv A]
    (Z U : (MvPowerSeries V A)ˣ)
    (hZ : (Z : MvPowerSeries V A).constantCoeff = 1)
    (hU : (U : MvPowerSeries V A).constantCoeff = 1) :
    referenceUV_formalSourceLog (↑(Z * U) : MvPowerSeries V A) -
      referenceUV_formalSourceLog (U : MvPowerSeries V A) =
        referenceUV_formalSourceLog (Z : MvPowerSeries V A) := by
  rw [referenceUV_formalSourceLog_mul Z U hZ hU, add_sub_cancel_right]

/-- Division by a normalized vacuum partition series subtracts exactly
its connected logarithm. The partition series need only have unit
constant coefficient, as they do for finite Gaussian integration. -/
theorem referenceUV_formalSourceLog_div_vacuum {V A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A] [HasUniqueDiv A]
    (Z U : (MvPowerSeries V A)ˣ)
    (hZ : (Z : MvPowerSeries V A).constantCoeff = 1)
    (hU : (U : MvPowerSeries V A).constantCoeff = 1) :
    referenceUV_formalSourceLog (↑(Z / U) : MvPowerSeries V A) =
      referenceUV_formalSourceLog (Z : MvPowerSeries V A) -
        referenceUV_formalSourceLog (U : MvPowerSeries V A) := by
  have hnorm : (↑(Z / U) : MvPowerSeries V A).constantCoeff = 1 := by
    have hc := congrArg (constantCoeff (σ := V) (R := A))
      (show (↑(Z / U) : MvPowerSeries V A) * ↑U = ↑Z by
        rw [← Units.val_mul, div_mul_cancel])
    simpa only [map_mul, hU, mul_one, hZ] using hc
  have h := referenceUV_formalSourceLog_mul (Z / U) U hnorm hU
  rw [div_mul_cancel] at h
  calc
    _ = (referenceUV_formalSourceLog (Z : MvPowerSeries V A) -
        referenceUV_formalSourceLog (U : MvPowerSeries V A)) := eq_sub_of_add_eq h.symm

private theorem pderiv_monomial_eq_zero_of_index_zero {V A : Type*} [CommRing A]
    (i : V) (a : V →₀ ℕ) (c : A) (h : a i = 0) :
    pderiv i (monomial a c : MvPowerSeries V A) = 0 := by
  classical
  ext b
  have hb : b + Finsupp.single i 1 ≠ a := by
    intro H
    have hi := congrArg (fun x : V →₀ ℕ => x i) H
    simp [h] at hi
  simp [coeff_pderiv, coeff_monomial, hb]

private theorem formalSourceLog_fullLabel_eq_zero_of_pderiv {V A : Type*} [Fintype V]
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z : (MvPowerSeries V A)ˣ) (hZ : (Z : MvPowerSeries V A).constantCoeff = 1)
    (i : V) (hi : pderiv i (Z : MvPowerSeries V A) = 0) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (Z : MvPowerSeries V A)) = 0 := by
  classical
  let b := referenceUV_labelIndex ((Finset.univ : Finset V).erase i)
  have hb : b + Finsupp.single i 1 = referenceUV_labelIndex (Finset.univ : Finset V) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [b]
    · simp [b, h, Ne.symm h, Finsupp.single_eq_of_ne]
  have hd := congrArg (coeff b) (referenceUV_pderiv_formalSourceLog Z hZ i)
  rw [referenceUV_logDerivative, hi, mul_zero, map_zero, coeff_pderiv, hb] at hd
  simpa [b] using hd

/-- A factorized vacuum label cancels from the full finite connected
coefficient whenever another label is present. The hypothesis is
the moment factorization for a scalar insertion, with `c` its value. -/
theorem referenceUV_finiteLog_fullLabel_eq_zero_of_vacuum_factor
    {V A : Type*} [Fintype V] [DecidableEq V] [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    [IsScalarTower ℚ ℂ A] [HasUniqueDiv A]
    (moment : Finset V → A) (i j : V) (hij : i ≠ j)
    (c : A) (h₀ : moment ∅ = 1)
    (hfactor : ∀ S : Finset V, i ∈ S → moment S = c * moment (S.erase i)) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog (Fintype.card V) (referenceUV_labeledIncrement moment)) = 0 := by
  classical
  let m (S : Finset V) := if i ∈ S then 0 else moment S
  let Z := 1 + referenceUV_labeledIncrement moment
  let T := 1 + referenceUV_labeledIncrement m
  let U := 1 + monomial (Finsupp.single i 1) c
  have hlabel (S : Finset V) : referenceUV_labelIndex S = 0 ↔ S = ∅ := by
    rw [← Finsupp.support_eq_empty, referenceUV_labelIndex_support]
  have hcoeff (f : Finset V → A) (hf : f ∅ = 1) (S : Finset V) :
      coeff (referenceUV_labelIndex S) (1 + referenceUV_labeledIncrement f) = f S := by
    rw [map_add, coeff_one, referenceUV_labeledIncrement_coeff, if_congr (hlabel S) rfl rfl]
    by_cases hs : S = ∅ <;> simp [hs, hf]
  have hm : m ∅ = 1 := by simp [m, h₀]
  have hT : T.constantCoeff = 1 := by
    have hc := hcoeff m hm ∅
    rw [(hlabel ∅).mpr rfl, coeff_zero_eq_constantCoeff_apply, hm] at hc
    exact hc
  have hU : U.constantCoeff = 1 := by
    have h : (0 : V →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro hh
      have := congrArg (fun a : V →₀ ℕ => a i) hh
      simp at this
    unfold U
    rw [← coeff_zero_eq_constantCoeff_apply, map_add, coeff_one, ite_eq_left rfl,
      coeff_monomial, if_neg h, add_zero]
  have hUT (S : Finset V) : coeff (referenceUV_labelIndex S) (U*T) = moment S := by
    unfold U
    rw [add_mul, one_mul, map_add, coeff_monomial_mul]
    change coeff (referenceUV_labelIndex S) (1 + referenceUV_labeledIncrement m) + _ = _
    rw [hcoeff m hm]
    have hle : Finsupp.single i 1 ≤ referenceUV_labelIndex S ↔ i ∈ S := by
      constructor
      · intro h
        by_contra hn
        have := h i
        simp [hn] at this
      · intro h a
        by_cases ha : a = i
        · subst a
          simp [h]
        · simp [Finsupp.single_eq_of_ne, ha, Ne.symm ha]
    by_cases hi : i ∈ S
    · have hsub : referenceUV_labelIndex S - Finsupp.single i 1 =
          referenceUV_labelIndex (S.erase i) := by
        ext a
        by_cases ha : a = i
        · subst a
          simp [hi]
        · simp [ha, Ne.symm ha, Finsupp.single_eq_of_ne]
      rw [ite_eq_left (hle.mpr hi), hsub]
      change m S + c * coeff (referenceUV_labelIndex (S.erase i))
        (1 + referenceUV_labeledIncrement m) = _
      rw [hcoeff m hm, hfactor S hi]
      simp [m, hi]
    · rw [ite_eq_right (fun h => hi (hle.mp h))]
      simp [m, hi]
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff.mpr
    (show IsUnit U.constantCoeff by rw [hU]; exact isUnit_one))
  obtain ⟨t, ht⟩ := (isUnit_iff_constantCoeff.mpr
    (show IsUnit T.constantCoeff by rw [hT]; exact isUnit_one))
  have hdu : pderiv j U = 0 := by
    unfold U
    rw [map_add, pderiv_one, zero_add]
    apply pderiv_monomial_eq_zero_of_index_zero
    simp [Finsupp.single_eq_of_ne, Ne.symm hij]
  have hdt : pderiv i T = 0 := by
    unfold T referenceUV_labeledIncrement
    rw [map_add, pderiv_one, zero_add, map_sum]
    apply Finset.sum_eq_zero
    intro S _
    by_cases h : i ∈ S
    · simp [m, h]
    · apply pderiv_monomial_eq_zero_of_index_zero
      simp [h]
  have logUT : referenceUV_formalSourceLog (U*T) =
      referenceUV_formalSourceLog U + referenceUV_formalSourceLog T := by
    simpa only [Units.val_mul, hu, ht] using
      referenceUV_formalSourceLog_mul u t (hu.symm ▸ hU) (ht.symm ▸ hT)
  have hlogUT : coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (U*T)) = 0 := by
    rw [logUT, map_add]
    have zu := formalSourceLog_fullLabel_eq_zero_of_pderiv u (hu.symm ▸ hU) j (hu.symm ▸ hdu)
    have zt := formalSourceLog_fullLabel_eq_zero_of_pderiv t (ht.symm ▸ hT) i (ht.symm ▸ hdt)
    rw [hu] at zu
    rw [ht] at zt
    rw [zu, zt, add_zero]
  have hdeg : (referenceUV_labelIndex (Finset.univ : Finset V)).degree ≤ Fintype.card V := by
    rw [Finsupp.degree_eq_sum]
    simp [referenceUV_labelIndex_apply]
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ (by simp [hU, hT]) _ _ hdeg] at hlogUT
  rw [← hlogUT]
  apply referenceUV_finiteLog_congr_squarefree
  intro S
  have hL := hcoeff moment h₀ S
  have hR := hUT S
  have h : coeff (referenceUV_labelIndex S) (Z - 1) =
      coeff (referenceUV_labelIndex S) (U*T - 1) := by
    rw [map_sub, map_sub, hR]
    exact congrArg (fun a : A => a - coeff (referenceUV_labelIndex S) 1) hL
  simpa [Z] using h

open Grassmann

/-- In the actual Gaussian shell cumulant, a scalar block vanishes
whenever another block is present. This removes field-independent
incoming blocks from the nonlinear shell contraction. -/
theorem referenceUV_gaussianCovarianceJointCumulant_eq_zero_of_scalar
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : V → GaussianExternalAlgebra n d)
    (hX : ∀ i, parityMap _ (X i) = X i) (i j : V) (hij : i ≠ j)
    (c : ℂ) (hc : X i = c • 1) :
    gaussianCovarianceJointCumulant C X = 0 := by
  classical
  letI : HasUniqueDiv (Algebra.even d) := HasUniqueDiv.of_module_rat _
  let m := referenceUV_evenGaussianMoment C X hX
  have h₀ : m ∅ = 1 := by
    apply Subtype.ext
    change externalCovarianceFunctional C (((∅ : Finset V).sort (· ≤ ·)).map X).prod = 1
    rw [← gaussianOccurrenceLift_jointMoment, gaussianJointMoment_empty]
  have he (S : Finset V) :
      (S.erase i).sort (· ≤ ·) = (S.sort (· ≤ ·)).erase i := by
    apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
      (((Finset.sortedLT_sort S).pairwise.erase i).sortedLT)
    intro k
    rw [(Finset.sort_nodup S (· ≤ ·)).mem_erase_iff]
    simp
  have hprod (l : List V) (hi : i ∈ l) :
      (l.map X).prod = c • ((l.erase i).map X).prod := by
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      by_cases h : a = i
      · subst a
        simp [hc, smul_mul_assoc]
      · have hil : i ∈ l := by simpa [Ne.symm h] using hi
        rw [List.erase_cons_tail (by simpa using h), List.map_cons, List.prod_cons, ih hil,
          mul_smul_comm]
        rfl
  have hfactor (S : Finset V) (hi : i ∈ S) :
      m S = algebraMap ℂ (Algebra.even d) c * m (S.erase i) := by
    apply Subtype.ext
    change externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod =
      algebraMap ℂ (Algebra d) c *
        externalCovarianceFunctional C (((S.erase i).sort (· ≤ ·)).map X).prod
    rw [he, hprod _ (by simpa using hi), map_smul, Algebra.smul_def]
  rw [← referenceUV_gaussianLogCoefficient_eq_cumulant C X hX]
  change ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
    (referenceUV_finiteLog (Fintype.card V) (referenceUV_labeledIncrement m)) :
    Algebra.even d) : Algebra d) = 0
  rw [referenceUV_finiteLog_fullLabel_eq_zero_of_vacuum_factor
    m i j hij (algebraMap ℂ (Algebra.even d) c) h₀ hfactor]
  rfl

end TiltedIsing.Impl.RG
