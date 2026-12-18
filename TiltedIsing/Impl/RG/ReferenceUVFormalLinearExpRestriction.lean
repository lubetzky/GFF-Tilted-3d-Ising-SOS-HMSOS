-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLinearExp
import Mathlib.Tactic

/-! # Square-free exponential coefficients on selected auxiliary labels -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Restricting a linear action to an indicated set of labels keeps
the corresponding insertion at each remaining label. -/
theorem referenceUV_killCompl_linearAction {V A : Type*} [Fintype V] [CommRing A]
    (S : Finset V) (X₀ : V → A) :
    killCompl (Function.Embedding.subtype (· ∈ S))
      (∑ i, monomial (Finsupp.single i 1) (X₀ i) : MvPowerSeries V A) =
      ∑ i : S, monomial (Finsupp.single i 1) (X₀ i) := by
  classical
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let F (i : V) := killCompl e (monomial (Finsupp.single i 1) (X₀ i))
  rw [map_sum]
  change (∑ i, F i) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)]
  · rw [Finset.sum_subtype S (fun _ => Iff.rfl) F]
    apply Finset.sum_congr rfl
    intro i _
    change killCompl e (monomial (Finsupp.single (e i) 1) (X₀ i)) = _
    rw [← Finsupp.embDomain_single, killCompl_monomial_embDomain]
  · unfold F
    apply killCompl_monomial_eq_zero
    rw [Finsupp.mem_range_embDomain_iff, Finsupp.support_single _ (by decide : (1 : ℕ) ≠ 0),
      Finset.coe_singleton, Set.singleton_subset_iff]
    exact fun ⟨j, hj⟩ => hi (hj ▸ j.property)

/-- Every square-free coefficient of the unintegrated linear
exponential is the product of the insertions on its selected labels. -/
theorem referenceUV_formalLinearExp_squarefree {V A : Type*}
    [Fintype V] [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (S : Finset V) (X₀ : V → A) :
    coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceExp
        (∑ i, monomial (Finsupp.single i 1) (X₀ i) : MvPowerSeries V A)) =
        ∏ i ∈ S, X₀ i := by
  classical
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let F : MvPowerSeries V A := ∑ i, monomial (Finsupp.single i 1) (X₀ i)
  let G : MvPowerSeries S A := ∑ i : S, monomial (Finsupp.single i 1) (X₀ i)
  let d := referenceUV_labelIndex (Finset.univ : Finset S)
  have he : Finsupp.embDomain e d = referenceUV_labelIndex S := by
    ext i
    by_cases hi : i ∈ S
    · let j : S := ⟨i, hi⟩
      change Finsupp.embDomain e d (e j) = _
      rw [Finsupp.embDomain_apply_self]
      simp [d, hi]
    · rw [Finsupp.embDomain_of_notMem_range]
      · simp [hi]
      · exact fun ⟨j, hj⟩ => hi (hj ▸ j.property)
  have hG : killCompl e F = G := referenceUV_killCompl_linearAction S X₀
  have hF₀ : F.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold F
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      coeff_monomial_ne (Finsupp.single_ne_zero.mpr (by decide : (1 : ℕ) ≠ 0)).symm _
  have hG₀ : G.constantCoeff = 0 := by
    rw [← hG, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl,
      Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hF₀]
  have hpow (m : ℕ) : coeff (referenceUV_labelIndex S) (F ^ m) = coeff d (G ^ m) := by
    rw [← hG, ← map_pow, coeff_killCompl, he]
  change coeff (referenceUV_labelIndex S) (referenceUV_formalSourceExp F) = _
  have heq : coeff (referenceUV_labelIndex S) (referenceUV_formalSourceExp F) =
      coeff d (referenceUV_formalSourceExp G) := by
    unfold referenceUV_formalSourceExp
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hF₀),
      PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG₀)]
    simp only [hpow]
  rw [heq]
  exact (referenceUV_formalLinearExp_fullLabel (fun i : S => X₀ i)).trans (Finset.prod_coe_sort S X₀)

end TiltedIsing.Impl.RG
