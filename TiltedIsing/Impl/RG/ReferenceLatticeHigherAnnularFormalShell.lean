-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTerminalShellSplit
public import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceShellFlow
import TiltedIsing.Impl.RG.ReferenceUVCommonCarrierLog
import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusOrientedMarkedScalar
import Mathlib.Tactic

/-! # Formal source action on the common adapted shell carrier -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann MvPowerSeries

/-- Gaussian integration at an arbitrary shell covariance, with surviving fields.
Its restriction to even polynomials supplies the coefficient map for the formal
coupling and source variables. -/
@[expose] noncomputable def referenceLatticeEvenShellExpectation {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    Algebra.even n →ₗ[ℂ] Algebra.even d where
  toFun x := ⟨externalCovarianceFunctional C (referenceUV_externalSubstitution P (x : Algebra n)),
    externalCovarianceFunctional_even _ _ (by
      rw [referenceUV_externalSubstitution_parityMap,
        (grassmannEven_iff_parityMap _).mp x.property])⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [Subalgebra.coe_smul, map_smul, RingHom.id_apply]

private theorem evenShellExpectation_one {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    referenceLatticeEvenShellExpectation C P 1 = 1 := by
  apply Subtype.ext
  change externalCovarianceFunctional C (referenceUV_externalSubstitution P 1) = 1
  rw [map_one]
  have hC : gaussianCovarianceFunctional C 1 = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord C
      (Fin.elim0 : Fin 0 → Fin n) (Fin.elim0 : Fin 0 → Fin n)
  simpa only [map_one, mul_one, hC, one_smul] using
    externalCovarianceFunctional_separated C (1 : Algebra n) (1 : Algebra d)

private theorem exponentialPartition_shell_constantCoeff {n d : ℕ} {V : Type*} [Fintype V]
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : V → Algebra.even n) :
    (referenceUV_exponentialPartition (referenceLatticeEvenShellExpectation C P) X).constantCoeff =
      1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change referenceLatticeEvenShellExpectation C P
    (∏ i : V, (((0 : V →₀ ℕ) i).factorial : ℂ)⁻¹ • X i ^ ((0 : V →₀ ℕ) i)) = 1
  simp [evenShellExpectation_one]

/-- A step of the formal effective action integrates the sum of the old fast band
and the newly added shell. The same even insertions serve all steps, including
the interaction and the separately labeled annular test insertions. -/
theorem referenceLatticeFormalSourceLog_shellStep
    {n d : ℕ} {V : Type*} [Fintype V] (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : V → Algebra.even n) :
    referenceUV_formalSourceShellStep (referenceLatticeEvenShellExpectation C₂ P).toAddMonoidHom
      (referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (referenceLatticeEvenShellExpectation C₁ LinearMap.id) X)) =
      referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (referenceLatticeEvenShellExpectation (C₁ + C₂) P) X) := by
  unfold referenceUV_formalSourceShellStep
  rw [referenceUV_formalSourceExp_formalSourceLog
    (exponentialPartition_shell_constantCoeff C₁ LinearMap.id X)]
  congr 1
  apply MvPowerSeries.ext
  intro a
  apply Subtype.ext
  let F : Algebra.even n := ∏ i, (((a i).factorial : ℂ)⁻¹) • X i ^ (a i)
  change externalCovarianceFunctional C₂ (referenceUV_externalSubstitution P
    (externalCovarianceFunctional C₁ (referenceUV_externalSubstitution LinearMap.id (F : Algebra n)))) =
    externalCovarianceFunctional (C₁ + C₂) (referenceUV_externalSubstitution P (F : Algebra n))
  exact (referenceUV_externalSubstitution_integrate_add C₁ C₂ P (F : Algebra n)).symm

/-- At every joint coupling and source order, the connected exterior scalar is
the same formal logarithm as the one built from the scalar Gaussian moments.
This identifies the field-free extraction before taking any cutoff limits. -/
theorem referenceLatticeFormalSourceLog_scalar
    {n d : ℕ} {V : Type*} [Fintype V] (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : V → Algebra.even n)
    (a : V →₀ ℕ) :
    (monomialBasis d).coord ∅
        ((coeff a (referenceUV_formalSourceLog
          (referenceUV_exponentialPartition (referenceLatticeEvenShellExpectation C P) X)) :
            Algebra.even d) : Algebra d) =
      coeff a (referenceUV_formalSourceLog (referenceUV_exponentialPartition
        ((gaussianCovarianceFunctional C).comp (Algebra.even n).val.toLinearMap) X)) := by
  let A : Algebra.even d →ₐ[ℂ] ℂ :=
    (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ).comp (Algebra.even d).val
  let Z := referenceUV_exponentialPartition (referenceLatticeEvenShellExpectation C P) X
  let W := referenceUV_exponentialPartition
    ((gaussianCovarianceFunctional C).comp (Algebra.even n).val.toLinearMap) X
  have hZ : Z.constantCoeff = 1 := exponentialPartition_shell_constantCoeff C P X
  have hZW : MvPowerSeries.map A.toRingHom Z = W := by
    apply MvPowerSeries.ext
    intro b
    rw [MvPowerSeries.coeff_map]
    let F : Algebra.even n := ∏ i, (((b i).factorial : ℂ)⁻¹) • X i ^ (b i)
    let P₀ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 0 := 0
    let G := referenceUV_externalSubstitution P (F : Algebra n)
    have hG : ExteriorAlgebra.map (LinearMap.id.prodMap P₀) G =
        referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0)
          (F : Algebra n) := by
      simp only [G, referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      congr 2
      ext x <;> simp [P₀]
    have hmap := referenceUV_gaussianWithSurvivors_map C P₀ G
    change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prodMap P₀) G) =
      ExteriorAlgebra.map P₀ (externalCovarianceFunctional C G) at hmap
    rw [hG, externalCovarianceFunctional_substitution_zero] at hmap
    have hs := congrArg (ExteriorAlgebra.algebraMapInv : Algebra 0 →ₐ[ℂ] ℂ) hmap
    change ExteriorAlgebra.algebraMapInv (gaussianCovarianceFunctional C (F : Algebra n) •
      (1 : Algebra 0)) = (ExteriorAlgebra.algebraMapInv : Algebra 0 →ₐ[ℂ] ℂ)
        (ExteriorAlgebra.map P₀ (externalCovarianceFunctional C G)) at hs
    rw [← AlgHom.comp_apply, augmentation_map P₀, map_smul, map_one, smul_eq_mul, mul_one] at hs
    exact hs.symm
  have hW : W.constantCoeff = 1 := by rw [← hZW, constantCoeff_map, hZ, map_one]
  rw [emptyCoord_eq_augmentation]
  change A (coeff a (referenceUV_formalSourceLog Z)) = coeff a (referenceUV_formalSourceLog W)
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog Z hZ a a.degree le_rfl,
    referenceUV_formalSourceLog_coeff_eq_finiteLog W hW a a.degree le_rfl]
  change A.toRingHom (coeff a (referenceUV_finiteLog a.degree (Z - 1))) = _
  rw [← MvPowerSeries.coeff_map]
  let Φ := MvPowerSeries.mapAlgHom (σ := V) A
  change coeff a (Φ (referenceUV_finiteLog a.degree (Z - 1))) = _
  have hΦ : Φ Z = W := hZW
  simp only [referenceUV_finiteLog, map_sum, map_sub, map_one, map_pow, map_smul, hΦ]

open scoped FourierTransform SchwartzMap

/-- The common-carrier step for the actual adapted annular labels. The covariance
accumulates the shells down from the ultraviolet cutoff, with the annular tests
and the Fourier-sampled interaction fixed throughout. -/
theorem referenceLatticeHigherAnnularFormalSourceLog_succ
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (N t : ℕ) :
    let D := referenceLatticeDatum χ B hB N
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let q := referenceLatticeModeMomentum B
    let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
    let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
    let X : Option (Fin m) → Algebra.even d := fun j =>
      j.elim ⟨referenceLatticeCarrierInteraction D 1 v,
        (referenceLatticeCarrierInteraction_even_zeroScalar D 1 v).1⟩
        (fun i => ⟨referenceLatticeCarrierSourceInsertion D (sources i),
          (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (sources i)).1⟩)
    let C (r : ℕ) := referenceLatticeCarrierDiagonalCovariance D
      (fun ω k => ∑ i ∈ Finset.range r,
        referenceLatticeShellPropagator χ q ((N : ℤ) - (i : ℤ)) ω k)
    let Cstep := referenceLatticeCarrierDiagonalCovariance D
      (referenceLatticeShellPropagator χ q ((N : ℤ) - (t : ℤ)))
    let E r := referenceLatticeEvenShellExpectation (C r) LinearMap.id
    let L r := referenceUV_formalSourceLog (referenceUV_exponentialPartition (E r) X)
    referenceUV_formalSourceShellStep
      (referenceLatticeEvenShellExpectation Cstep LinearMap.id).toAddMonoidHom (L t) =
      L (t + 1) := by
  intro D d q v sources X C Cstep E L
  have hC : C (t + 1) = C t + Cstep := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, Cstep, referenceLatticeCarrierDiagonalCovariance, Finset.sum_range_succ, mul_add]
    · simp [C, Cstep, referenceLatticeCarrierDiagonalCovariance, hij]
  dsimp only [L, E]
  rw [hC]
  exact referenceLatticeFormalSourceLog_shellStep (C t) Cstep LinearMap.id X

/-! ### Statement

The carrier and independent source labels in the last theorem are fixed at the
actual period and cutoff, with the sampled potential of P and the annular
insertions associated to J. The next covariance adds the shell N − t.
The equality is at every joint degree, including the scalar exterior
coordinate by the preceding theorem. These are finite-shell identities for
the reference action.
-/

end TiltedIsing.Impl.RG
