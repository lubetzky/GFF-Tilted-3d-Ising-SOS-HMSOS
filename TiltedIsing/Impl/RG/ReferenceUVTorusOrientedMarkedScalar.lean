-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedDerivativePairing
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence

/-! # Scalar one-marked cancellation with arbitrary retained fields -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem emptyCoord_eq_augmentation (d : ℕ) :
    (monomialBasis d).coord ∅ =
      (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ).toLinearMap := by
  apply (monomialBasis d).ext
  intro U
  by_cases hU : U = ∅
  · subst U
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      monomialBasis_empty, AlgHom.toLinearMap_apply, map_one]
  · have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    have haug : ExteriorAlgebra.algebraMapInv (monomialBasis d U) = (0 : ℂ) := by
      change ExteriorAlgebra.algebraMapInv ((Pi.basisFun ℂ (Fin (2 * d))).ExteriorAlgebra U) = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * d)))
        (n := U.card) rfl, ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, map_list_prod]
      simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
        ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
      exact zero_pow hpos.ne'
    simpa [Module.Basis.coord_apply, hU, Ne.symm hU] using haug.symm

private theorem augmentation_map {d e : ℕ} (T : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) :
    (ExteriorAlgebra.algebraMapInv : Algebra e →ₐ[ℂ] ℂ).comp (ExteriorAlgebra.map T) =
      (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) := by
  ext x
  simp [ExteriorAlgebra.algebraMapInv]

private theorem cumulant_externalMap
    {n d e : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (L : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.map
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L) (X i)) =
      ExteriorAlgebra.map L (gaussianCovarianceJointCumulant C X) := by
  classical
  let J := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L
  have h (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map (fun i => ExteriorAlgebra.map J (X i))).prod =
      ExteriorAlgebra.map L (externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod) := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map (ExteriorAlgebra.map J ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact externalCovarianceFunctional_map_prodMap C L _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Surjective f
  · rw [ite_eq_left hf, ite_eq_left hf, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
      h (Finset.univ.filter fun i => f i = j)))
  · simp [hf]

/-- The empty coordinate is independent of the linear map on the retained
generators. This allows a scalar cancellation to be used in the marked
products before their exterior degree is selected. -/
theorem referenceUV_cumulant_emptyCoord_eq_of_externalMaps
    {I : Type*} [Fintype I] [LinearOrder I] {n d e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : I → Algebra n)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (Q : GeneratorSpace n →ₗ[ℂ] GeneratorSpace e) :
    (monomialBasis d).coord ∅
      (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i))) =
    (monomialBasis e).coord ∅
      (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution Q (X i))) := by
  simp_rw [referenceUV_externalSubstitution_eq_map_id P, referenceUV_externalSubstitution_eq_map_id Q]
  rw [cumulant_externalMap, cumulant_externalMap,
    emptyCoord_eq_augmentation, emptyCoord_eq_augmentation]
  change (ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map P)) _ =
    (ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map Q)) _
  rw [augmentation_map, augmentation_map]

/-- For the modulated Ward interaction the scalar part of a single point
density cumulant vanishes with any retained-generator map. -/
theorem referenceUV_torusOneMarkedCumulant_scalar_zero_of_modulatedSample
    (P : GMT20WardTorusParameters) (σ : ℝ × ℝ) (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hHat : referenceUV_potentialFourier L (v ∘ Neg.neg) =
      referenceDensityModulatedSample σ (gmt20WardPotentialSample P L))
    (J : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    (monomialBasis d).coord ∅ (referenceUV_torusOneMarkedCumulant (r := r)
      L hL M h n v (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) J ω z) = 0 := by
  let J₀ : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace 0 := 0
  let χ : Fin 0 → Bool := Fin.elim0
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
  let X : Fin ((r+0)+1) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
    Fin.lastCases (referenceUV_densityOnTorus L hL M ω z)
    (fun i : Fin (r+0) => referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i)
  have read {e : ℕ} (K : GeneratorSpace _ →ₗ[ℂ] GeneratorSpace e) :
      referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ K ω z =
        gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution K (X i)) := by
    rw [referenceUV_torusOneMarkedCumulant_eq_lastCases_reflected L hL M h n v hv
      χ φ (fun i => Fin.elim0 i) K ω z]
    apply congrArg (gaussianCovarianceJointCumulant C)
    funext i
    refine Fin.lastCases (motive := fun i =>
      Fin.lastCases (referenceUV_externalSubstitution K (referenceUV_densityOnTorus L hL M ω z))
        (fun k : Fin (r+0) => referenceUV_externalSubstitution K
          (referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ k)) i =
        referenceUV_externalSubstitution K (X i)) ?_ ?_ i
    · simp only [X, Fin.lastCases_last]
    · intro k
      simp only [X, Fin.lastCases_castSucc]
  change (monomialBasis d).coord ∅
      (referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ J ω z) = 0
  rw [read J, referenceUV_cumulant_emptyCoord_eq_of_externalMaps C X J J₀, ← read J₀]
  have hz := referenceUV_torusOneMarkedCumulant_zero_of_modulatedSample P σ r L hL M h n v hv hHat ω z
  change referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ J₀ ω z = 0 at hz
  rw [hz, map_zero]

end TiltedIsing.Impl.RG
