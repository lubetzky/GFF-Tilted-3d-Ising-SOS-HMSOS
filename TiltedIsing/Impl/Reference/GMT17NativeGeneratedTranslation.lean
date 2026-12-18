-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeWickStepTranslation
public import TiltedIsing.Impl.Reference.GMT17NativeFiniteTrajectory
import TiltedIsing.Impl.Reference.GMT17NativeBareTranslation
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Translation of every generated finite potential

Twisted translation commutes with substitution, homogeneous rescaling,
shell integration, and the scalar-normalized logarithm. The bare and
subtracted actions are already translation invariant. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped ExteriorAlgebra

private theorem dropInternal_gen (n : ℕ) (i : Fin (4 * pairCount n)) :
    dropInternal n (ExteriorAlgebra.ι ℂ (Pi.single i 1)) =
      (if InPhiBlock i then (1 : ℂ) else 0) • ExteriorAlgebra.ι ℂ (Pi.single i 1) := by
  change dropInternal n (gen i) = _ • gen i
  rw [dropInternal, torus_gen]

private theorem dropInternal_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    dropInternal n (ExteriorAlgebra.ι ℂ (majoranaVector n x γ)) =
      ExteriorAlgebra.ι ℂ (majoranaVector n x γ) := by
  simp only [majoranaVector, map_smul, dropInternal_gen,
    ite_eq_left (inPhi_fieldIndex n _ γ), one_smul]

private theorem dropInternal_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    dropInternal n (ExteriorAlgebra.ι ℂ (internalVector n x γ)) = 0 := by
  simp only [internalVector, map_smul, dropInternal_gen,
    ite_eq_right (not_inPhi_internalIndex n _ γ), zero_smul, smul_zero]

private theorem dropInternal_translateBoth (n : ℕ) (t : Position) (U : Alg (pairCount n)) :
    dropInternal n (ExteriorAlgebra.map (translateBothGen n t) U) =
      translateSlow n t (dropInternal n U) := by
  have h : (dropInternal n).comp (ExteriorAlgebra.map (translateBothGen n t)) =
      (translateSlow n t).comp (dropInternal n) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ _).ext fun i => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι, Pi.basisFun_apply]
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, translateBothGen_majoranaVector]
      simp only [map_smul, dropInternal_majorana, translateSlow, ExteriorAlgebra.map_apply_ι,
        translateSlowGen_majoranaVector]
    · obtain ⟨x, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
      rw [← internalVector_lift, translateBothGen_internalVector]
      simp only [map_smul, dropInternal_internal, smul_zero, map_zero]
  exact AlgHom.congr_fun h U

/-- The actual Wick integration of (6.51) intertwines translation of
both blocks and translation of the remaining external block. -/
theorem translateSlow_majoranaPartialWick (n j : ℕ) (z : ℂ) (t : Position)
    (U : Alg (pairCount n)) :
    translateSlow n t (majoranaPartialWick n (finiteCovariance n j z) U) =
      majoranaPartialWick n (finiteCovariance n j z)
        (ExteriorAlgebra.map (translateBothGen n t) U) := by
  have hC := finiteCovariance_skew n j z
  let B := internalPairing n (finiteCovariance n j z)
  let hB := internalPairing_alternating_of_skew n _ hC
  simp only [majoranaPartialWick_eq_exteriorWick_of_skew n _ hC]
  change translateSlow n t (dropInternal n (exteriorWick B hB U)) =
    dropInternal n (exteriorWick B hB (ExteriorAlgebra.map (translateBothGen n t) U))
  rw [exteriorWick_natural_of_pairing _ B B hB hB
    (internalPairing_translateBothGen n j z t), dropInternal_translateBoth]

private theorem shiftGen_single {m : ℕ} (i : Fin (4 * m)) :
    shiftGen (Pi.single i 1) =
      if hi : i.val < 2 * m then Pi.single i 1 + Pi.single ⟨i.val + 2 * m, by omega⟩ 1
      else 0 := by
  rw [← Pi.basisFun_apply ℂ _ i, shiftGen, Module.Basis.constr_basis, Pi.basisFun_apply]

theorem shiftGen_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    shiftGen (majoranaVector n x γ) = majoranaVector n x γ + internalVector n x γ := by
  have hi : (fieldIndex (reduceSite n x) γ).val < 2 * pairCount n := inPhi_fieldIndex n _ γ
  simp only [majoranaVector, internalVector, map_smul, shiftGen_single, dite_eq_left hi, smul_add, internalIndex]

theorem shiftGen_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    shiftGen (internalVector n x γ) = 0 := by
  have hi : ¬ (internalIndex n (reduceSite n x) γ).val < 2 * pairCount n :=
    not_inPhi_internalIndex n _ γ
  simp only [internalVector, map_smul, shiftGen_single, dite_eq_right hi, smul_zero]

private theorem translateBoth_substitute (n : ℕ) (t : Position) (U : Alg (pairCount n)) :
    ExteriorAlgebra.map (translateBothGen n t) (substitute U) =
      substitute (translateSlow n t U) := by
  have h : (ExteriorAlgebra.map (translateBothGen n t)).comp (substitute (m := pairCount n)) =
      substitute.comp (translateSlow n t) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ _).ext fun i => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι, Pi.basisFun_apply, substitute, translateSlow]
    congr 1
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, shiftGen_majorana, map_add, translateBothGen_majoranaVector,
        translateBothGen_internalVector, translateSlowGen_majoranaVector, map_smul,
        shiftGen_majorana, smul_add]
    · obtain ⟨x, γ, hxi⟩ := exists_internalIndex_of_not_inPhi n i hi
      rw [translateSlowGen_single_internal n t hi, ← hxi, ← internalVector_lift,
        shiftGen_internal, map_zero]
  exact AlgHom.congr_fun h U

theorem rescaleEven_of_degree {m k : ℕ} (c : ℂ) (x : Alg m)
    (hx : x ∈ ⋀[ℂ]^k (Gen m)) :
    rescaleEven c x = c ^ (k / 2) • x := by
  have hz (S : Finset (Fin (4 * m))) (hS : k ≠ S.card) : (basis m).repr x S = 0 := by
    simp only [basis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
    apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
    · simpa using hS
    · exact hx
  rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, Finset.smul_sum, rescaleEven, Module.Basis.constr_basis]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : k = S.card
  · rw [hS, smul_comm]
  · rw [hz S hS, zero_smul, zero_smul, smul_zero]

private theorem translateSlow_rescaleEven (n : ℕ) (t : Position) (c : ℂ)
    (U : Alg (pairCount n)) :
    translateSlow n t (rescaleEven c U) = rescaleEven c (translateSlow n t U) := by
  change ((translateSlow n t).toLinearMap.comp (rescaleEven c)) U =
    ((rescaleEven c).comp (translateSlow n t).toLinearMap) U
  apply LinearMap.congr_fun
  refine (basis (pairCount n)).ext fun S => ?_
  have hS : translateSlow n t (basis (pairCount n) S) ∈ ⋀[ℂ]^S.card (Gen (pairCount n)) := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [basis_eq_ιMulti_self, translateSlow, ExteriorAlgebra.map_apply_ιMulti]
    exact Set.mem_range_self _
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [rescaleEven_of_degree c _ hS, rescaleEven, Module.Basis.constr_basis, map_smul]

theorem translateSlow_connectedStep_of_invariant (n j : ℕ) (t : Position)
    (V : Alg (pairCount n)) (hV : translateSlow n t V = V) :
    translateSlow n t (connectedStep n j V) = connectedStep n j V := by
  have hP : translateSlow n t (preparedPotential n V) = preparedPotential n V := by
    rw [preparedPotential, translateSlow_rescaleEven, map_sub, hV, translateSlow_kineticPotential]
  have hI : translateSlow n t (shellIntegral n j V) = shellIntegral n j V := by
    rw [shellIntegral, translateSlow_majoranaPartialWick]
    congr 1
    simp only [expTrunc, map_sum, map_smul, map_pow, translateBoth_substitute, hP]
  unfold connectedStep
  nth_rw 1 [logNormalized]
  simp only [map_sum, map_smul, map_pow, map_sub, map_one, hI, logNormalized]

/-- The actual finite connected recursion preserves twisted translation
at every fixed scale, including across the antiperiodic seams. -/
theorem finitePotential_translate (n j : ℕ) (v : ℝ) (t : Position) :
    translateSlow n t (finitePotential n v j) = finitePotential n v j := by
  induction j with
  | zero => exact translateSlow_barePotential n v t
  | succ j ih =>
    rw [finitePotential]
    exact translateSlow_connectedStep_of_invariant n j t _ ih

end TiltedIsing.Impl.Reference.GMT17Native
