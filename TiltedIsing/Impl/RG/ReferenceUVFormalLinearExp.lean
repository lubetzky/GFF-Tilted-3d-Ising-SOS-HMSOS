-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalBlockExpansion
import Mathlib.Tactic

/-! # Square-free coefficients of the exponential of a linear action -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem labelIndex_singleton {V : Type*} [DecidableEq V] (i : V) :
    referenceUV_labelIndex {i} = Finsupp.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [h, Finsupp.single_eq_of_ne]

private theorem linearAction_eq_increment {V A : Type*} [Fintype V] [CommRing A]
    (X₀ : V → A) :
    (∑ i, monomial (Finsupp.single i 1) (X₀ i) : MvPowerSeries V A) =
    referenceUV_labeledIncrement (fun S => if S.card = 1 then ∏ i ∈ S, X₀ i else 0) := by
  classical
  unfold referenceUV_labeledIncrement
  simp_rw [apply_ite, map_zero]
  rw [← Finset.sum_filter]
  have h : (((Finset.univ : Finset V).powerset.erase ∅).filter (fun S => S.card = 1)) =
      (Finset.univ : Finset V).powersetCard 1 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.mem_powersetCard, Finset.subset_univ, and_true, true_and]
    constructor
    · exact And.right
    · exact fun hS => ⟨by intro hz; simp [hz] at hS, hS⟩
  rw [h, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, labelIndex_singleton, Finset.prod_singleton]

private theorem linearAction_coeff_pow_fullLabel {V A : Type*} [Fintype V] [CommRing A]
    (X₀ : V → A) (s : ℕ) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      ((∑ i, monomial (Finsupp.single i 1) (X₀ i) : MvPowerSeries V A) ^ s) =
      if s = Fintype.card V then (s.factorial : A) * ∏ i, X₀ i else 0 := by
  classical
  rw [linearAction_eq_increment, referenceUV_labeledIncrement_coeff_pow]
  let H (f : V → Fin s) (j : Fin s) := Finset.univ.filter fun i => f i = j
  have hterm (f : V → Fin s) :
      (if Function.Surjective f then
        ∏ j, if (H f j).card = 1 then ∏ i ∈ H f j, X₀ i else 0 else 0) =
      if Function.Bijective f then ∏ i, X₀ i else 0 := by
    by_cases hb : Function.Bijective f
    · rw [ite_eq_left hb, ite_eq_left hb.2]
      have hH (j : Fin s) : H f j = {(Equiv.ofBijective f hb).symm j} := by
        ext i
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ((Equiv.ofBijective f hb).eq_symm_apply).symm
      simp_rw [hH, Finset.card_singleton, ite_true, Finset.prod_singleton]
      exact Fintype.prod_equiv (Equiv.ofBijective f hb).symm _ _ fun _ => rfl
    · rw [ite_eq_right hb]
      by_cases hs : Function.Surjective f
      · rw [ite_eq_left hs]
        have hinj : ¬ Function.Injective f := fun hi => hb ⟨hi, hs⟩
        unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨i, j, hij, hne⟩ := hinj
        have hcard : (H f (f i)).card ≠ 1 := by
          intro he
          obtain ⟨k, hk⟩ := Finset.card_eq_one.mp he
          have h₁ : i ∈ H f (f i) := by simp [H]
          have h₂ : j ∈ H f (f i) := by simp [H, hij]
          rw [hk, Finset.mem_singleton] at h₁ h₂
          exact hne (h₁.trans h₂.symm)
        exact Finset.prod_eq_zero (Finset.mem_univ (f i)) (ite_eq_right hcard)
      · rw [ite_eq_right hs]
  change (∑ f : V → Fin s, if Function.Surjective f then
        ∏ j, if (H f j).card = 1 then ∏ i ∈ H f j, X₀ i else 0 else 0) = _
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  let T : Finset (V → Fin s) := Finset.univ.filter Function.Bijective
  change (∑ f ∈ T, ∏ i, X₀ i) = _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hs : s = Fintype.card V
  · have e : V ≃ Fin s := (Fintype.equivFin V).trans (finCongr hs.symm)
    have he : (V ≃ Fin s) ≃ T :=
      ⟨fun f => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.bijective⟩⟩,
        fun f => Equiv.ofBijective f.val (Finset.mem_filter.mp f.property).2,
        fun f => by ext i; rfl, fun _ => rfl⟩
    have hc : T.card = s.factorial := by
      rw [← Fintype.card_coe, ← Fintype.card_congr he, Fintype.card_equiv e, hs]
    rw [hc, ite_eq_left hs]
  · have hT : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h := Fintype.card_congr (Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      exact hs ((Fintype.card_fin s) ▸ h.symm)
    simp [hT, hs]

/-- Before integrating a linear action, its full labeled exponential
coefficient is the product of the insertions. The exponential
factorial cancels the number of auxiliary label orders. -/
theorem referenceUV_formalLinearExp_fullLabel {V A : Type*}
    [Fintype V] [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (X₀ : V → A) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceExp
        (∑ i, monomial (Finsupp.single i 1) (X₀ i) : MvPowerSeries V A)) = ∏ i, X₀ i := by
  classical
  let F : MvPowerSeries V A := ∑ i, monomial (Finsupp.single i 1) (X₀ i)
  let d := referenceUV_labelIndex (Finset.univ : Finset V)
  have hF : F.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold F
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      coeff_monomial_ne (Finsupp.single_ne_zero.mpr (by decide : (1 : ℕ) ≠ 0)).symm _
  unfold referenceUV_formalSourceExp
  change coeff d ((PowerSeries.exp A).subst F) = _
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hF)]
  have hpow (s : ℕ) : coeff d (F ^ s) =
      if s = Fintype.card V then (s.factorial : A) * ∏ i, X₀ i else 0 :=
    linearAction_coeff_pow_fullLabel X₀ s
  simp_rw [hpow]
  rw [finsum_eq_single _ (Fintype.card V)]
  · rw [ite_eq_left rfl, PowerSeries.coeff_exp, IsScalarTower.algebraMap_apply ℚ ℂ A,
      smul_eq_mul, ← map_natCast (algebraMap ℂ A), ← mul_assoc, ← map_mul]
    simp [one_div, Nat.factorial_ne_zero]
  · intro j hj
    rw [ite_eq_right hj, smul_zero]

end TiltedIsing.Impl.RG
