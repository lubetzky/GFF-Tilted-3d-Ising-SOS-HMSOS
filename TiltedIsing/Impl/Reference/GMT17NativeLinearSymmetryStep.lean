-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeGeneratedTranslation
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Linear field symmetries of the finite connected step

The linear changes in (B.2) and (B.3) act on both Grassmann blocks.
Their action through the Gaussian step and normalization is independent
of the specific site and flavor permutations.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped ExteriorAlgebra

private noncomputable def keepExternalGen (n : ℕ) : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) :=
  diagGen fun i => if InPhiBlock i then 1 else 0

private theorem keepExternalGen_single (n : ℕ) (i : Fin (4 * pairCount n)) :
    keepExternalGen n (Pi.single i 1) =
      (if InPhiBlock i then (1 : ℂ) else 0) • (Pi.single i 1 : Gen (pairCount n)) := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [keepExternalGen, diagGen]
  · simp [keepExternalGen, diagGen, Pi.single_eq_of_ne hk]

private theorem keepExternalGen_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    keepExternalGen n (majoranaVector n x γ) = majoranaVector n x γ := by
  simp only [majoranaVector, map_smul, keepExternalGen_single,
    ite_eq_left (inPhi_fieldIndex n _ γ), one_smul]

private theorem keepExternalGen_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    keepExternalGen n (internalVector n x γ) = 0 := by
  simp only [internalVector, map_smul, keepExternalGen_single,
    ite_eq_right (not_inPhi_internalIndex n _ γ), zero_smul, smul_zero]

private theorem map_comm_of_comp_comm {m : ℕ} (F G : Gen m →ₗ[ℂ] Gen m)
    (h : G.comp F = F.comp G) (W : Alg m) :
    ExteriorAlgebra.map G (ExteriorAlgebra.map F W) =
      ExteriorAlgebra.map F (ExteriorAlgebra.map G W) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, h]

private theorem map_rescaleEven {m : ℕ} (F : Gen m →ₗ[ℂ] Gen m) (c : ℂ) (W : Alg m) :
    ExteriorAlgebra.map F (rescaleEven c W) = rescaleEven c (ExteriorAlgebra.map F W) := by
  change ((ExteriorAlgebra.map F).toLinearMap.comp (rescaleEven c)) W =
    ((rescaleEven c).comp (ExteriorAlgebra.map F).toLinearMap) W
  apply LinearMap.congr_fun
  refine (basis m).ext fun S => ?_
  have hS : ExteriorAlgebra.map F (basis m S) ∈ ⋀[ℂ]^S.card (Gen m) := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
    exact Set.mem_range_self _
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [rescaleEven_of_degree c _ hS, rescaleEven, Module.Basis.constr_basis, map_smul]

/-- Propagate a linear site and flavor symmetry through the exact step once
its pairing and localized kinetic polynomial have been checked. -/
theorem map_connectedStep_of_fieldSymmetry (n j : ℕ) (V : Alg (pairCount n))
    (F : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n)) (τ : Leg → Leg) (s : Leg → ℂ)
    (hPhi : ∀ a : Leg, F (majoranaVector n a.1 a.2) =
      s a • majoranaVector n (τ a).1 (τ a).2)
    (hInt : ∀ a : Leg, F (internalVector n a.1 a.2) =
      s a • internalVector n (τ a).1 (τ a).2)
    (hPair : ∀ a b : Leg, (s a * s b) *
      finiteCovariance n j (ratio n V) (τ a) (τ b) =
        finiteCovariance n j (ratio n V) a b)
    (hV : ExteriorAlgebra.map F V = V)
    (hKin : ExteriorAlgebra.map F (kineticPotential n V) = kineticPotential n V) :
    ExteriorAlgebra.map F (connectedStep n j V) = connectedStep n j V := by
  let B := internalPairing n (finiteCovariance n j (ratio n V))
  have hB := internalPairing_alternating_of_skew n _ (finiteCovariance_skew n j (ratio n V))
  have hk : (keepExternalGen n).comp F = F.comp (keepExternalGen n) := by
    refine (Pi.basisFun ℂ _).ext fun i => ?_
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, keepExternalGen_majorana, hPhi (liftSite x, γ),
        map_smul, keepExternalGen_majorana]
    · obtain ⟨x, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
      rw [← internalVector_lift, keepExternalGen_internal, hInt (liftSite x, γ),
        map_smul, keepExternalGen_internal, map_zero, smul_zero]
  have hs : shiftGen.comp F = F.comp shiftGen := by
    refine (Pi.basisFun ℂ _).ext fun i => ?_
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, shiftGen_majorana, map_add, hPhi (liftSite x, γ),
        hInt (liftSite x, γ), map_smul, shiftGen_majorana, smul_add]
    · obtain ⟨x, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
      rw [← internalVector_lift, shiftGen_internal, hInt (liftSite x, γ), map_smul,
        shiftGen_internal, map_zero, smul_zero]
  have he : B.compl₁₂ F F = B := by
    refine (Pi.basisFun ℂ _).ext fun i => (Pi.basisFun ℂ _).ext fun k => ?_
    simp only [LinearMap.compl₁₂_apply, Pi.basisFun_apply, B]
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, hPhi (liftSite x, γ)]
      simp only [map_smul, internalPairing_external_arg, smul_zero, LinearMap.zero_apply]
    · by_cases hki : InPhiBlock k
      · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n k hki
        rw [← majoranaVector_lift, hPhi (liftSite x, γ)]
        simp only [map_smul, internalPairing_external_arg_right, smul_zero]
      · obtain ⟨x, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
        obtain ⟨y, δ, rfl⟩ := exists_internalIndex_of_not_inPhi n k hki
        rw [← internalVector_lift, ← internalVector_lift, hInt (liftSite x, γ),
          hInt (liftSite y, δ)]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [internalPairing_internalVectors n j _ (τ (liftSite x, γ)) (τ (liftSite y, δ)),
          internalPairing_internalVectors n j _ (liftSite x, γ) (liftSite y, δ)]
        rw [← mul_assoc, mul_comm (s (liftSite y, δ)) (s (liftSite x, γ))]
        exact hPair (liftSite x, γ) (liftSite y, δ)
  have hpair (X Y : Gen (pairCount n)) : B (F X) (F Y) = B X Y :=
    LinearMap.congr_fun (LinearMap.congr_fun he X) Y
  have hW (W : Alg (pairCount n)) :
      ExteriorAlgebra.map F (majoranaPartialWick n (finiteCovariance n j (ratio n V)) W) =
        majoranaPartialWick n (finiteCovariance n j (ratio n V)) (ExteriorAlgebra.map F W) := by
    simp only [majoranaPartialWick_eq_exteriorWick_of_skew n _ (finiteCovariance_skew n j _)]
    change ExteriorAlgebra.map F (ExteriorAlgebra.map (keepExternalGen n) (exteriorWick B hB W)) =
      ExteriorAlgebra.map (keepExternalGen n) (exteriorWick B hB (ExteriorAlgebra.map F W))
    rw [map_comm_of_comp_comm (keepExternalGen n) F hk.symm,
      exteriorWick_natural_of_pairing F B B hB hB hpair]
  have hSub (W : Alg (pairCount n)) :
      ExteriorAlgebra.map F (substitute W) = substitute (ExteriorAlgebra.map F W) :=
    map_comm_of_comp_comm shiftGen F hs.symm W
  have hI : ExteriorAlgebra.map F (shellIntegral n j V) = shellIntegral n j V := by
    simp only [shellIntegral, hW, hSub, expTrunc, map_sum, map_smul, map_pow,
      preparedPotential, map_rescaleEven, map_sub, hV, hKin]
  nth_rw 1 [connectedStep, logNormalized]
  simp only [map_sum, map_smul, map_pow, map_sub, map_one, hI, connectedStep, logNormalized]

end TiltedIsing.Impl.Reference.GMT17Native
