-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParitySelectiveExchange
import Mathlib.Tactic

/-! # Exchange of a single independent Gaussian flavor

Physical fields are exchanged with sign `+1`; their
doubled auxiliary partners with sign `-1`. All statements concern the
actual Berezin Gaussian functional.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Dimers

@[simp] private theorem dirac_finSum_symm_addNat {n : ℕ} (i : Fin n) :
    finSumFinEquiv.symm (i.addNat n) = Sum.inr i := by
  simpa only [finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat] using
    (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm_apply_apply (Sum.inr i)

/-- Black and white coordinate vectors determine a linear map. -/
theorem diracGenerator_linear_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f g : GeneratorSpace n →ₗ[ℂ] M)
    (hb : ∀ i, f (blackVector i) = g (blackVector i))
    (hw : ∀ i, f (whiteVector i) = g (whiteVector i)) : f = g := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  by_cases hi : i.val < n
  · have he : (Pi.basisFun ℂ (Fin (2 * n))) i = blackVector ⟨i.val, hi⟩ := by
      rw [Pi.basisFun_apply]; rfl
    rw [he]; exact hb _
  · have he : (Pi.basisFun ℂ (Fin (2 * n))) i = whiteVector ⟨i.val - n, by omega⟩ := by
      rw [Pi.basisFun_apply]
      unfold whiteVector
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    rw [he]; exact hw _

/-- The doubled selector includes both physical and auxiliary copies. -/
@[expose] def diracDoubledSelector {n : ℕ} (P : Fin n → Prop) (i : Fin (n + n)) : Prop :=
  Sum.elim P P (finSumFinEquiv.symm i)

/-- Auxiliary colors need the opposite sign under exchange. -/
@[expose] def diracDoubledExchangeSign (n : ℕ) (i : Fin (n + n)) : ℂ :=
  Sum.elim (fun _ => 1) (fun _ => -1) (finSumFinEquiv.symm i)

theorem diracDoubledExchange_bilinearForm {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : Fin n → Prop)
    (hcross : ∀ i j, (P i ↔ ¬P j) → C i j = 0)
    (hskew : ∀ i j, P i → P j → C j i = -C i j) :
    ExteriorAlgebra.map
      (diracSelectiveExchange (diracDoubledSelector P) (diracDoubledExchangeSign n))
      (bilinearForm (n + n) (windowGaussianKernel C.transpose)) =
        bilinearForm (n + n) (windowGaussianKernel C.transpose) := by
  apply diracSelectiveExchange_bilinearForm
  · intro i j hij
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [windowGaussianKernel]
      | inr j =>
        have hne : i ≠ j := by
          intro he; subst j
          simp only [diracDoubledSelector, Equiv.symm_apply_apply, Sum.elim_inl,
            Sum.elim_inr] at hij
          tauto
        simp [windowGaussianKernel, Matrix.one_apply, hne]
    | inr i =>
      cases j with
      | inl j =>
        have hne : i ≠ j := by
          intro he; subst j
          simp only [diracDoubledSelector, Equiv.symm_apply_apply, Sum.elim_inl,
            Sum.elim_inr] at hij
          tauto
        simp [windowGaussianKernel, Matrix.one_apply, hne]
      | inr j =>
        have hc : C j i = 0 := hcross j i (by
          simpa only [diracDoubledSelector, Equiv.symm_apply_apply, Sum.elim_inr,
            iff_not_comm] using hij)
        simp [windowGaussianKernel, hc]
  · intro i j hi hj
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i =>
      cases j <;> simp [windowGaussianKernel, diracDoubledExchangeSign, Matrix.one_apply, eq_comm] <;> split_ifs <;> norm_num
    | inr i =>
      cases j with
      | inl j => simp [windowGaussianKernel, diracDoubledExchangeSign, Matrix.one_apply, eq_comm] <;> split_ifs <;> norm_num
      | inr j =>
        have hc := hskew i j (by simpa [diracDoubledSelector] using hi)
          (by simpa [diracDoubledSelector] using hj)
        simp [windowGaussianKernel, diracDoubledExchangeSign, hc]

/-- The physical inclusion intertwines selective exchange with its signed
doubled realization. -/
theorem diracDoubledExchange_physical {n : ℕ} (P : Fin n → Prop) :
    (gaussianGeneratorMap (windowIndex n) (windowIndex n)).comp
      (diracSelectiveExchange P (fun _ => 1)) =
    (diracSelectiveExchange (diracDoubledSelector P) (diracDoubledExchangeSign n)).comp
      (gaussianGeneratorMap (windowIndex n) (windowIndex n)) := by
  apply diracGenerator_linear_ext
  · intro i
    simp only [LinearMap.comp_apply, diracSelectiveExchange_black, map_smul,
      gaussianGeneratorMap_white, gaussianGeneratorMap_black]
    split_ifs <;> simp_all [diracDoubledSelector, diracDoubledExchangeSign, windowIndex]
  · intro i
    simp only [LinearMap.comp_apply, diracSelectiveExchange_white, map_smul,
      gaussianGeneratorMap_white, gaussianGeneratorMap_black]
    split_ifs <;> simp_all [diracDoubledSelector, diracDoubledExchangeSign, windowIndex]

/-- Exchange on one independent skew block preserves the actual Gaussian
expectation of every exterior polynomial. No invertibility of `C` is needed. -/
theorem gaussianCovarianceFunctional_selectiveExchange {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : Fin n → Prop)
    (hcross : ∀ i j, (P i ↔ ¬P j) → C i j = 0)
    (hskew : ∀ i j, P i → P j → C j i = -C i j) (F : Algebra n) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (diracSelectiveExchange P (fun _ => 1)) F) =
        gaussianCovarianceFunctional C F := by
  unfold gaussianCovarianceFunctional
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExpectationLinearMap_apply]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, diracDoubledExchange_physical,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact diracGaussian_symmetry_of_bilinearForm _ _ _
    (diracDoubledExchange_bilinearForm C P hcross hskew) _

end TiltedIsing.Impl.RG
