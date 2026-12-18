-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
public import TiltedIsing.Impl.Reference.GMT17NativeGeneratedTranslation
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic

/-! # The horizontal reflection through a regulated Wick integral

The actual partial Wick map (6.51) conjugates the dressing ratio
under (B.1). Both the external projection and the substitution of the
two Grassmann blocks commute with the same generator transformation. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem conjugateExterior_commute_of_generators
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : M →ₛₗ[starRingEnd ℂ] M) (G : M →ₗ[ℂ] M)
    (h : ∀ x, G (F x) = F (G x)) (U : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.map G (conjugateExterior F U) =
      conjugateExterior F (ExteriorAlgebra.map G U) := by
  induction U using ExteriorAlgebra.induction with
  | algebraMap c => simp only [conjugateExterior_algebraMap, AlgHom.commutes]
  | ι x => simp only [conjugateExterior_ι, ExteriorAlgebra.map_apply_ι, h]
  | mul U V hU hV => simp only [map_mul, hU, hV]
  | add U V hU hV => simp only [map_add, hU, hV]

private theorem horizontalPairing_internal (n j : ℕ) (z : ℂ) (a b : Leg) :
    internalPairing n (finiteCovariance n j (star z))
        (horizontalReflectGen n (internalVector n a.1 a.2))
        (horizontalReflectGen n (internalVector n b.1 b.2)) =
      star (internalPairing n (finiteCovariance n j z)
        (internalVector n a.1 a.2) (internalVector n b.1 b.2)) := by
  simp only [horizontalReflectGen_internal, map_smul, LinearMap.smul_apply, smul_eq_mul,
    internalPairing_internalVectors]
  rw [internalPairing_internalVectors n j (star z) (reflectY a.1, a.2) (reflectY b.1, b.2),
    finiteCovariance_reflectY_star, star_star]
  by_cases h : a.2 = b.2
  · have hs : horizontalFieldSign b.2 = horizontalFieldSign a.2 := congrArg _ h.symm
    rw [hs, ← mul_assoc, ← pow_two, horizontalFieldSign_sq, one_mul]
  · simp [finiteCovariance, h]

private theorem horizontalPairing_basis (n j : ℕ) (z : ℂ)
    (i k : Fin (4 * pairCount n)) :
    internalPairing n (finiteCovariance n j (star z))
        (horizontalReflectGen n (Pi.single i 1)) (horizontalReflectGen n (Pi.single k 1)) =
      star (internalPairing n (finiteCovariance n j z) (Pi.single i 1) (Pi.single k 1)) := by
  by_cases hi : InPhiBlock i
  · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, horizontalReflectGen_majorana]
    simp only [map_smul, internalPairing_external_arg, smul_zero, LinearMap.zero_apply, star_zero]
  · by_cases hk : InPhiBlock k
    · obtain ⟨y, δ, rfl⟩ := exists_fieldIndex_of_inPhi n k hk
      rw [← majoranaVector_lift, horizontalReflectGen_majorana]
      simp only [map_smul, internalPairing_external_arg_right, smul_zero, star_zero]
    · obtain ⟨x, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
      obtain ⟨y, δ, rfl⟩ := exists_internalIndex_of_not_inPhi n k hk
      rw [← internalVector_lift, ← internalVector_lift]
      exact horizontalPairing_internal n j z (liftSite x, γ) (liftSite y, δ)

private theorem horizontalPairing (n j : ℕ) (z : ℂ) (X Y : Gen (pairCount n)) :
    internalPairing n (finiteCovariance n j (star z))
        (horizontalReflectGen n X) (horizontalReflectGen n Y) =
      star (internalPairing n (finiteCovariance n j z) X Y) := by
  let F := horizontalReflectGen n
  let D := internalPairing n (finiteCovariance n j (star z))
  let B := internalPairing n (finiteCovariance n j z)
  let K := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap
  let b := Pi.basisFun ℂ (Fin (4 * pairCount n))
  have h (i : Fin (4 * pairCount n)) :
      (D (F (b i))) ∘ₛₗ F = K ∘ₛₗ (B (b i)) := by
    apply b.ext
    intro k
    simpa only [LinearMap.comp_apply, F, D, B, b, K, Pi.basisFun_apply,
      LinearEquiv.coe_coe, starLinearEquiv_apply] using horizontalPairing_basis n j z i k
  have e : (LinearMap.BilinForm.flipHom D (F Y) ∘ₛₗ F) =
      K ∘ₛₗ (LinearMap.BilinForm.flipHom B Y) := by
    apply b.ext
    intro i
    simpa only [LinearMap.comp_apply, LinearMap.BilinForm.flip_apply] using LinearMap.congr_fun (h i) Y
  simpa only [LinearMap.comp_apply, LinearMap.BilinForm.flip_apply, F, D, B, K,
    LinearEquiv.coe_coe, starLinearEquiv_apply] using LinearMap.congr_fun e X

private noncomputable def keepExternal (n : ℕ) : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) :=
  diagGen fun i => if InPhiBlock i then 1 else 0

private theorem diagGen_apply_single {m : ℕ} (f : Fin (4 * m) → ℂ) (i : Fin (4 * m)) :
    diagGen f (Pi.single i 1) = f i • Pi.single i 1 := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [diagGen]
  · simp [diagGen, Pi.single_eq_of_ne hk]

private theorem keepExternal_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    keepExternal n (majoranaVector n x γ) = majoranaVector n x γ := by
  simp only [keepExternal, majoranaVector, map_smul, diagGen_apply_single,
    ite_eq_left (inPhi_fieldIndex n _ γ), one_smul]

private theorem keepExternal_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    keepExternal n (internalVector n x γ) = 0 := by
  simp only [keepExternal, internalVector, map_smul, diagGen_apply_single,
    ite_eq_right (not_inPhi_internalIndex n _ γ), zero_smul, smul_zero]

private theorem horizontalReflect_dropInternal (n : ℕ) (U : Alg (pairCount n)) :
    dropInternal n (horizontalReflect n U) = horizontalReflect n (dropInternal n U) := by
  unfold horizontalReflect dropInternal torus
  change ExteriorAlgebra.map (keepExternal n) (conjugateExterior (horizontalReflectGen n) U) =
    conjugateExterior (horizontalReflectGen n) (ExteriorAlgebra.map (keepExternal n) U)
  apply conjugateExterior_commute_of_generators
  intro x
  change ((keepExternal n) ∘ₛₗ (horizontalReflectGen n)) x =
    ((horizontalReflectGen n) ∘ₛₗ (keepExternal n)) x
  apply LinearMap.congr_fun
  refine (Pi.basisFun ℂ _).ext fun i => ?_
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  by_cases hi : InPhiBlock i
  · obtain ⟨y, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, keepExternal_majorana, horizontalReflectGen_majorana,
      map_smul, keepExternal_majorana]
  · obtain ⟨y, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
    rw [← internalVector_lift, keepExternal_internal, map_zero, horizontalReflectGen_internal,
      map_smul, keepExternal_internal, smul_zero]

/-- For the actual integrated finite fields, (B.1) commutes with Wick
integration and conjugates the incoming ratio in the dressed line. -/
theorem horizontalReflect_majoranaPartialWick (n j : ℕ) (z : ℂ)
    (U : Alg (pairCount n)) :
    horizontalReflect n (majoranaPartialWick n (finiteCovariance n j z) U) =
      majoranaPartialWick n (finiteCovariance n j (star z)) (horizontalReflect n U) := by
  simp only [majoranaPartialWick_eq_exteriorWick_of_skew n _ (finiteCovariance_skew n j _)]
  rw [← horizontalReflect_dropInternal]
  congr 1
  symm
  unfold horizontalReflect
  exact exteriorWick_conjugate_of_pairing (horizontalReflectGen n) _ _ _ _
    (horizontalPairing n j z) U

/-- Substituting the sum of the external and internal variables in
(6.51) intertwines the two conjugate reflections. -/
theorem horizontalReflect_substitute (n : ℕ) (U : Alg (pairCount n)) :
    substitute (horizontalReflect n U) = horizontalReflect n (substitute U) := by
  unfold horizontalReflect substitute
  change ExteriorAlgebra.map shiftGen (conjugateExterior (horizontalReflectGen n) U) =
    conjugateExterior (horizontalReflectGen n) (ExteriorAlgebra.map shiftGen U)
  apply conjugateExterior_commute_of_generators
  intro x
  change (shiftGen ∘ₛₗ (horizontalReflectGen n)) x = ((horizontalReflectGen n) ∘ₛₗ shiftGen) x
  apply LinearMap.congr_fun
  refine (Pi.basisFun ℂ _).ext fun i => ?_
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  by_cases hi : InPhiBlock i
  · obtain ⟨y, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, horizontalReflectGen_majorana, map_smul, shiftGen_majorana,
      shiftGen_majorana, map_add, horizontalReflectGen_majorana,
      horizontalReflectGen_internal, smul_add]
  · obtain ⟨y, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
    rw [← internalVector_lift, shiftGen_internal, map_zero, horizontalReflectGen_internal,
      map_smul, shiftGen_internal, smul_zero]

end TiltedIsing.Impl.Reference.GMT17Native
