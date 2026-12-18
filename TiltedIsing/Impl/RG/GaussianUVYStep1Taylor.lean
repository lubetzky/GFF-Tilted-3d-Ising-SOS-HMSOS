-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1ReadoutCoefficients
public import TiltedIsing.Impl.RG.GaussianUVYStep1MarkedReadouts
public import TiltedIsing.Impl.RG.GaussianUVYStep1SeriesBridge
public import TiltedIsing.Impl.RG.DressedReferenceParity
public import TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51 GMT20Parameters
open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

theorem packet8UV_even_mem_center_local {m : ℕ} {X : Alg m}
    (hX : TiltedIsing.Impl.RG.Packet9ReferenceEven X) :
    X ∈ Subalgebra.center ℂ (Alg m) := by
  rw [Subalgebra.mem_center_iff]
  intro Y
  exact (hX.commute Y).eq.symm

theorem packet8UV_phiMode_odd_local (b L : ℝ) (p : Bool)
    (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap (Gen (irDim b L)) (phiMode b L p n w) = -phiMode b L p n w := by
  classical
  unfold phiMode
  split_ifs
  · simp [phi, gen, parityMap]
  · simp

theorem packet8UV_nativeVertex_even_local (P : GMT20Parameters)
    (g L : ℝ) (N : ℤ) :
    TiltedIsing.Impl.RG.Packet9ReferenceEven
      (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N) := by
  classical
  simp only [Packet9ReferenceEven, gmt20NativeUVVertex, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    ((g : ℂ) / (L : ℂ)^6) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [packet8UV_phiMode_odd_local]

theorem packet8UV_profileInsertion_even_local (P : GMT20Parameters)
    (L : ℝ) (N : ℤ) (J : ℤˣ → ℝ × ℝ → ℂ) :
    TiltedIsing.Impl.RG.Packet9ReferenceEven
      (gmt20NativeProfileInsertion P packet7C3UVProfile L N J) := by
  classical
  simp only [Packet9ReferenceEven, gmt20NativeProfileInsertion, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    (((P.Z : ℂ) * (L : ℂ)^4)⁻¹) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [packet8UV_phiMode_odd_local]

@[expose] noncomputable def packet8UVFormalCenterPartition
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) : MvPowerSeries (Option (Fin 2)) ℂ := by
  let m := irDim (gmt20NativeUVRadius N) L
  let P := packet7C3Parameters D
  let B := gmt20NativeUVBareColourMap m
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let Vc : Subalgebra.center ℂ (Alg m) :=
    ⟨V, packet8UV_even_mem_center_local (packet8UV_nativeVertex_even_local P 1 L N)⟩
  let Hc : Fin 2 → Subalgebra.center ℂ (Alg m) := fun i =>
    ⟨H i, packet8UV_even_mem_center_local (packet8UV_profileInsertion_even_local P L N (J i))⟩
  let X : Option (Fin 2) → Subalgebra.center ℂ (Alg m) := fun i =>
    match i with
    | none => Vc
    | some j => Hc j
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile
    (packet7InitialRadius D) L N)
  let E : Subalgebra.center ℂ (Alg m) →ₗ[ℂ] ℂ :=
    ((gaussianCovarianceFunctional C).comp B.toLinearMap).comp
      (Subalgebra.val (Subalgebra.center ℂ (Alg m))).toLinearMap
  exact referenceUV_exponentialPartition E X

private theorem packet8UV_formalVertex_nilpotent
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) :
    let m := irDim (gmt20NativeUVRadius N) L
    let P := packet7C3Parameters D
    (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N) ^ (4 * m + 1) = 0 := by
  classical
  intro m P
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then
        (0 : Alg m) else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    by_cases hcut : packet7C3UVProfile.cutoff P L N n = 0
    · simp [hcut]
    · simpa [hcut] using GMT20Parameters.scalarPart_phiMode
        (gmt20NativeUVRadius N) L p n w
  have hV : scalarPart V = 0 := by
    simp only [V, gmt20NativeUVVertex, map_smul, map_sum, scalarPart_mul,
      hfield, zero_mul, mul_zero, smul_zero, Finset.sum_const_zero]
  exact pow_eq_zero_of_scalarPart_eq_zero hV

/-- The four scalar source readouts are the coupling restrictions of one
finite Gaussian partition and its one and two source derivatives. -/
theorem packet8UVFourReadoutTaylor_eq_formalPartition (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    packet8UVSectionTaylor (fun u => packet8UVMarkedMomentReadout D L N J ∅ u) =
        referenceUV_couplingRestriction (packet8UVFormalCenterPartition D L N J) ∧
    packet8UVSectionTaylor (fun u => packet8UVMarkedMomentReadout D L N J {0} u) =
        referenceUV_couplingRestriction
          (pderiv (some 0) (packet8UVFormalCenterPartition D L N J)) ∧
    packet8UVSectionTaylor (fun u => packet8UVMarkedMomentReadout D L N J {1} u) =
        referenceUV_couplingRestriction
          (pderiv (some 1) (packet8UVFormalCenterPartition D L N J)) ∧
    packet8UVSectionTaylor (fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u) =
        referenceUV_couplingRestriction
          (pderiv (some 0) (pderiv (some 1) (packet8UVFormalCenterPartition D L N J))) := by
  classical
  let m := irDim (gmt20NativeUVRadius N) L
  let P := packet7C3Parameters D
  let B := gmt20NativeUVBareColourMap m
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let Vc : Subalgebra.center ℂ (Alg m) :=
    ⟨V, packet8UV_even_mem_center_local (packet8UV_nativeVertex_even_local P 1 L N)⟩
  let Hc : Fin 2 → Subalgebra.center ℂ (Alg m) := fun i =>
    ⟨H i, packet8UV_even_mem_center_local (packet8UV_profileInsertion_even_local P L N (J i))⟩
  let X : Option (Fin 2) → Subalgebra.center ℂ (Alg m) := fun i =>
    match i with
    | none => Vc
    | some j => Hc j
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile
    (packet7InitialRadius D) L N)
  let E : Subalgebra.center ℂ (Alg m) →ₗ[ℂ] ℂ :=
    ((gaussianCovarianceFunctional C).comp B.toLinearMap).comp
      (Subalgebra.val (Subalgebra.center ℂ (Alg m))).toLinearMap
  let Z := referenceUV_exponentialPartition E X
  have hpow : V ^ (4 * m + 1) = 0 := packet8UV_formalVertex_nilpotent D L N
  have hpow' (r : ℕ) (hr : 4 * m + 1 ≤ r) : V ^ r = 0 := by
    rw [← Nat.sub_add_cancel hr, pow_add, hpow, mul_zero]
  have h0 : packet8UVSectionTaylor
      (fun u => packet8UVMarkedMomentReadout D L N J ∅ u) =
      referenceUV_couplingRestriction Z := by
    apply PowerSeries.ext
    intro r
    rw [packet8UVSectionTaylor, PowerSeries.coeff_mk,
      packet8UVMarkedMomentReadout_iteratedDeriv,
      referenceUV_coeff_couplingRestriction]
    by_cases hr : r < 4 * m + 1
    · have hcut : r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
      simp only [hcut, if_pos]
      simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, B, V, C,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
        Finsupp.single_apply, Fintype.prod_option, Fintype.prod_sum_type,
        Finset.sort_empty]
    · have hlarge : 4 * m + 1 ≤ r := by omega
      have hcut : ¬ r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
      simp only [hcut, if_neg]
      simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, B, V, C,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
        Finsupp.single_apply, Fintype.prod_option, Fintype.prod_sum_type,
        map_pow, hpow' r hlarge, Finset.sort_empty]
  have h1 : packet8UVSectionTaylor
      (fun u => packet8UVMarkedMomentReadout D L N J {0} u) =
      referenceUV_couplingRestriction (pderiv (some 0) Z) := by
    apply PowerSeries.ext
    intro r
    rw [packet8UVSectionTaylor, PowerSeries.coeff_mk,
      packet8UVMarkedMomentReadout_iteratedDeriv]
    change _ = PowerSeries.coeff r (referenceUV_restrictedSourceDerivative 0 Z)
    rw [referenceUV_coeff_restrictedSourceDerivative]
    by_cases hr : r < 4 * m + 1
    · have hcut : r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
      simp only [hcut, if_pos]
      simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, Hc, B, V, H, C,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
        Finsupp.single_apply, Finsupp.add_apply, Fintype.prod_option, Fintype.prod_sum_type,
        Finset.sort_singleton]
    · have hlarge : 4 * m + 1 ≤ r := by omega
      have hcut : ¬ r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
      simp only [hcut, if_neg]
      simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, Hc, B, V, H, C,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
        Finsupp.single_apply, Finsupp.add_apply, Fintype.prod_option, Fintype.prod_sum_type,
        map_pow, hpow' r hlarge, Finset.sort_singleton]
  have h2 : packet8UVSectionTaylor
      (fun u => packet8UVMarkedMomentReadout D L N J {1} u) =
      referenceUV_couplingRestriction (pderiv (some 1) Z) := by
    apply PowerSeries.ext
    intro r
    rw [packet8UVSectionTaylor, PowerSeries.coeff_mk,
      packet8UVMarkedMomentReadout_iteratedDeriv]
    change _ = PowerSeries.coeff r (referenceUV_restrictedSourceDerivative 1 Z)
    rw [referenceUV_coeff_restrictedSourceDerivative]
    by_cases hr : r < 4 * m + 1
    · have hcut : r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
      simp only [hcut, if_pos]
      simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, Hc, B, V, H, C,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
        Finsupp.single_apply, Finsupp.add_apply, Fintype.prod_option, Fintype.prod_sum_type,
        Finset.sort_singleton]
    · have hlarge : 4 * m + 1 ≤ r := by omega
      have hcut : ¬ r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
      simp only [hcut, if_neg]
      simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, Hc, B, V, H, C,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
        Finsupp.single_apply, Finsupp.add_apply, Fintype.prod_option, Fintype.prod_sum_type,
        map_pow, hpow' r hlarge, Finset.sort_singleton]
  have h01 : packet8UVSectionTaylor
      (fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u) =
      referenceUV_couplingRestriction (pderiv (some 0) (pderiv (some 1) Z)) := by
    apply PowerSeries.ext
    intro r
    rw [packet8UVSectionTaylor, PowerSeries.coeff_mk,
      packet8UVMarkedMomentReadout_iteratedDeriv]
    rw [referenceUV_coeff_restrictedTwoSourceDerivative Z (by decide : (0 : Fin 2) ≠ 1)]
    · by_cases hr : r < 4 * m + 1
      · have hcut : r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
        simp only [hcut, if_pos]
        simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, Hc, B, V, H, C,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
          Finsupp.single_apply, Finsupp.add_apply, Fintype.prod_option, Fintype.prod_sum_type,
          Finset.sort_insert]
      · have hlarge : 4 * m + 1 ≤ r := by omega
        have hcut : ¬ r < 4 * irDim (gmt20NativeUVRadius N) L + 1 := by omega
        simp only [hcut, if_neg]
        simp [m, P, Z, X, referenceUV_exponentialPartition, coeff_apply, E, Vc, Hc, B, V, H, C,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
          Finsupp.single_apply, Finsupp.add_apply, Fintype.prod_option, Fintype.prod_sum_type,
          map_pow, hpow' r hlarge, Finset.sort_insert]
  exact ⟨h0, h1, h2, h01⟩

end TiltedIsing.Impl.RG.Weak51

end
