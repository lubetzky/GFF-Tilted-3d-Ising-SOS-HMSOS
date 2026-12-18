-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
public import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
import TiltedIsing.Impl.RG.ReferenceUVCommonCarrierLog
import Mathlib.Tactic

/-! # Common-carrier formal integration for the Appendix C.3 band

These identities concern the finite formal action, with all source labels
retained. The position-space shell identity also needs the signed pairing
of this action with the restored position coefficients.
-/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The diagonal C.3 Fourier covariance splits on an arbitrary common
carrier. In particular the upper carrier stays fixed across the shell step. -/
theorem nativeUVC3BandCovariance_add (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) :
    nativeUVC3BandCovariance L hL h k M + nativeUVC3BandCovariance L hL k N M =
      nativeUVC3BandCovariance L hL h N M := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, nativeUVC3BandCovariance, Matrix.diagonal_apply_eq,
      ← mul_add, nativeUVC3BandMultiplier, ← add_div]
    push_cast
    congr 2
    ring
  · simp [nativeUVC3BandCovariance, Matrix.diagonal_apply_ne _ hij, hij]

/-- Integration on the even exterior algebra with an arbitrary linear
test for the surviving fields. -/
@[expose] noncomputable def nativeUVIntegration {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) : Algebra.even n →ₗ[ℂ] Algebra.even d where
  toFun x := ⟨externalCovarianceFunctional C (referenceUV_externalSubstitution P x.val),
    externalCovarianceFunctional_even _ _ (by
      rw [referenceUV_externalSubstitution_parityMap,
        (grassmannEven_iff_parityMap _).mp x.property])⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [Subalgebra.coe_smul, map_smul, RingHom.id_apply]

/-- The Gaussian integration is normalized regardless of covariance. -/
theorem nativeUVIntegration_one {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) : nativeUVIntegration C P 1 = 1 := by
  apply Subtype.ext
  change externalCovarianceFunctional C (referenceUV_externalSubstitution P 1) = 1
  rw [map_one]
  have h := gaussianOccurrenceLift_jointMoment C
    (fun _ : ℕ => (1 : GaussianExternalAlgebra n d)) ∅
  rw [gaussianJointMoment_empty] at h
  simpa using h.symm

/-- Integrating two independent blocks in succession gives integration
against the covariance sum, with the external test applied at the end. -/
theorem nativeUVIntegration_comp {n d : ℕ} (C D : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    (nativeUVIntegration D P).comp (nativeUVIntegration C LinearMap.id) =
      nativeUVIntegration (C + D) P := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (referenceUV_externalSubstitution_integrate_add C D P x.val).symm

/-- The finite Fourier partition series has unit joint constant. -/
theorem nativeUVExponentialPartition_constantCoeff {V : Type*} [Fintype V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : V → Algebra.even n) :
    (referenceUV_exponentialPartition (nativeUVIntegration C P) X).constantCoeff = 1 := by
  change (nativeUVIntegration C P (∏ i, ((Nat.factorial 0 : ℂ)⁻¹) • X i ^ (0 : ℕ))) = 1
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Finset.prod_const_one] using nativeUVIntegration_one C P

/-- A Fourier partition series computed by even-algebra integration is the
existing Gaussian partition series with the same surviving fields. -/
theorem nativeUVExponentialPartition_eq_gaussian {V : Type*} [Fintype V] [LinearOrder V]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : V → Algebra.even n) :
    referenceUV_exponentialPartition (nativeUVIntegration C P) X =
      referenceUV_gaussianPartitionSeries C (fun i => referenceUV_externalSubstitution P (X i).val)
        (fun i => by rw [referenceUV_externalSubstitution_parityMap,
          (grassmannEven_iff_parityMap _).mp (X i).property]) := by
  classical
  apply MvPowerSeries.ext
  intro a
  apply Subtype.ext
  let W (i : V) : Algebra.even n := ((a i).factorial : ℂ)⁻¹ • (X i) ^ (a i)
  let A : Algebra.even n →ₐ[ℂ] GaussianExternalAlgebra n d :=
    (referenceUV_externalSubstitution P).comp (Algebra.even n).val
  let E := externalCovarianceFunctional C (d := d)
  change E (A (∏ i, W i)) = E (((a.support.sort (· ≤ ·)).map (fun i =>
    ((a i).factorial : ℂ)⁻¹ • referenceUV_externalSubstitution P (X i).val ^ (a i))).prod)
  have hW (i : V) : ((a i).factorial : ℂ)⁻¹ • referenceUV_externalSubstitution P (X i).val ^ (a i) =
      A (W i) := by
    simp only [A, W, map_smul, map_pow, AlgHom.comp_apply]
    rfl
  simp only [hW]
  rw [show (fun i => A (W i)) = A ∘ W from rfl]
  rw [← List.map_map, ← map_list_prod, ← List.prod_toFinset W (a.support.sort_nodup (· ≤ ·)),
    Finset.sort_toFinset]
  congr 2
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  simp [W, Finsupp.notMem_support_iff.mp hi]

/-- The formal log of the actual finite Fourier action below a C.3 shell
is obtained from the log above it by the normalized shell map. This is an
identity of all coefficients in the coupling and independent source labels. -/
theorem nativeUVC3FormalLog_shellStep {V : Type*} [Fintype V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    let C a b := -nativeUVC3BandCovariance L hL a b M
    referenceUV_formalSourceShellStep (nativeUVIntegration (C h k) P).toAddMonoidHom
      (referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (C k N) LinearMap.id) X)) =
      referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (C h N) P) X) := by
  intro C
  let G := nativeUVIntegration (C k N) LinearMap.id
  let E := nativeUVIntegration (C h k) P
  let Z := referenceUV_exponentialPartition G X
  have hZ : Z.constantCoeff = 1 := nativeUVExponentialPartition_constantCoeff _ _ X
  have hC : C k N + C h k = C h N := by
    dsimp only [C]
    rw [← neg_add, add_comm, nativeUVC3BandCovariance_add]
  have hE : E.comp G = nativeUVIntegration (C h N) P := by
    rw [nativeUVIntegration_comp, hC]
  have hmap : referenceUV_multivariateSeriesMap E.toAddMonoidHom Z =
      referenceUV_exponentialPartition (E.comp G) X := by
    apply MvPowerSeries.ext
    intro a
    rfl
  change referenceUV_formalSourceShellStep E.toAddMonoidHom (referenceUV_formalSourceLog Z) = _
  rw [referenceUV_formalSourceShellStep, referenceUV_formalSourceExp_formalSourceLog hZ,
    hmap, hE]

end TiltedIsing.Impl.Reference
