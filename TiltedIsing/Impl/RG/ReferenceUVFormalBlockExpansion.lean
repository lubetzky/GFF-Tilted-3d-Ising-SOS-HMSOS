-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalBlockSubstitution
import Mathlib.Tactic

/-! # The finite sum over auxiliary incoming blocks -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A square-free joint coefficient after substituting block monomials
is the finite sum of the corresponding square-free auxiliary
coefficients. A selected family of blocks contributes just when their
joint indices sum to the prescribed one. -/
theorem referenceUV_coeff_fullLabel_blockSubst {I V A : Type*}
    [Fintype I] [Fintype V] [CommRing A]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (F : MvPowerSeries I A) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (MvPowerSeries.subst (referenceUV_blockMonomial a) F) =
      ∑ s ∈ (Finset.univ : Finset I).powerset with
        referenceUV_labelIndex (Finset.univ : Finset V) =
          referenceUV_blockIndex a (referenceUV_labelIndex s),
        coeff (referenceUV_labelIndex s) F := by
  classical
  let d := referenceUV_labelIndex (Finset.univ : Finset V)
  let c := fun b => if d = referenceUV_blockIndex a b then coeff b F else 0
  let T := (Finset.univ : Finset I).powerset
  have hs : Function.support c ⊆ ↑(T.image referenceUV_labelIndex) := by
    intro b hb
    have h : d = referenceUV_blockIndex a b := by
      by_contra h
      exact hb (ite_eq_right h)
    refine Finset.mem_image.mpr ⟨b.support, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    exact referenceUV_blockIndex_auxiliary_squarefree a ha b h.ge
  have hi : Function.Injective (referenceUV_labelIndex (V := I)) :=
    fun s t h => by simpa using congrArg Finsupp.support h
  rw [referenceUV_coeff_blockSubst a ha]
  change (∑ᶠ b, c b) = _
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image (fun _ _ _ _ h => hi h)]
  simp only [c, d, T, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl

/-- An independently labeled linear action reproduces the sum over
incoming block coefficients after the block substitution. -/
theorem referenceUV_subst_linear_blockAction {I V A : Type*}
    [Fintype I] [CommRing A]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (X₀ : I → A) :
    MvPowerSeries.subst (referenceUV_blockMonomial a)
      (∑ i, monomial (Finsupp.single i 1) (X₀ i)) =
      ∑ i, monomial (a i) (X₀ i) := by
  classical
  have h : HasSubst (referenceUV_blockMonomial (A := A) a) := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply, referenceUV_blockMonomial, coeff_monomial_ne (ha i).symm]
  rw [← coe_substAlgHom h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_substAlgHom, subst_monomial h, Finsupp.prod_single_index (by simp),
    pow_one, referenceUV_blockMonomial, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one, RingHom.id_apply]

/-- Finite expansion of the full joint shell coefficient by incoming
block labels and their chosen exterior sectors. Each summand is the
full-label coefficient on the indicated auxiliary subset. -/
theorem referenceUV_formalSourceShellStep_fullLabel_eq_auxiliarySum
    {I V A B : Type*} [Fintype I] [Fintype V]
    [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0) (X₀ : I → A) (E : A →+ B) (hE : E 1 = 1) :
    let F : MvPowerSeries I A := ∑ i, monomial (Finsupp.single i 1) (X₀ i)
    let U : MvPowerSeries V A := ∑ i, monomial (a i) (X₀ i)
    let d := referenceUV_labelIndex (Finset.univ : Finset V)
    coeff d (referenceUV_formalSourceShellStep E U) =
      ∑ s ∈ (Finset.univ : Finset I).powerset with d =
        referenceUV_blockIndex a (referenceUV_labelIndex s),
        coeff (referenceUV_labelIndex s) (referenceUV_formalSourceShellStep E F) := by
  classical
  intro F U d
  have hF : F.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold F
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      coeff_monomial_ne (Finsupp.single_ne_zero.mpr (by decide : (1 : ℕ) ≠ 0)).symm _
  have hu : MvPowerSeries.subst (referenceUV_blockMonomial a) F = U :=
    referenceUV_subst_linear_blockAction a ha X₀
  rw [← hu, ← referenceUV_formalSourceShellStep_blockSubst a ha E hE F hF]
  exact referenceUV_coeff_fullLabel_blockSubst a ha _

end TiltedIsing.Impl.RG
