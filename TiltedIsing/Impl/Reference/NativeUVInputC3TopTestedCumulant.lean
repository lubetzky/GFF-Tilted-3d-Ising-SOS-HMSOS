-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedBlocks
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality

/-! # Restored C.3 measures read in tested finite cumulants -/

public section

open MeasureTheory MvPowerSeries
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Performing the last linear projection on the retained generators
commutes with the signed finite cumulant for every labelled insertion. -/
theorem nativeUVC3TestedCumulant_map_retained {n d e : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I] (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (V : I → Algebra n) :
    ExteriorAlgebra.map R (gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution P (V i))) =
      gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution (R.comp P) (V i)) := by
  rw [← referenceLatticeUV_jointCumulant_map]
  congr 1
  funext i
  simp only [referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, LinearMap.prodMap_apply,
    LinearMap.id_apply]

/-- The signed coefficient of finite Fourier insertions integrated against
independent torus tests equals the restored C.3 measure pairing. This
identity retains the coupling and source factorials and permits an
arbitrary linear projection on the surviving generators. -/
theorem nativeUVC3TopTestedCumulant_coord_eq_restoredPairings
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (J : Fin q → ReferenceUVSquareTorus L → ℂ)
    (hJ : ∀ i, Continuous (J i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) :
    let V : Fin (r+q) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction L hL (M+1) 1
        (referenceUV_potentialFourier L v))
        (fun i => ∫ z : ReferenceUVSquareTorus L, J i z •
          referenceUV_densityOnTorus L hL (M+1) (χ i) z)
    let Q := fun (β : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) β.1 β.2 x)
    let T := fun (β : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u β Q
      (fun i x => J i (referenceUV_toSquareTorus L x))
    (∀ β, Measurable (T β)) → (∀ β, ∃ C : ℝ, ∀ y, ‖T β y‖ ≤ C) →
    (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) *
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-nativeUVC3TopBandCovariance L hL top 0 M)
        (fun i => referenceUV_externalSubstitution P (V i))) =
      ∑ β, ∫ᵛ y, T β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) L hL v top 0 M χ β j] := by
  intro V Q T hT hbound
  let φ (i : Fin q) (x : ℝ × ℝ) := J i (referenceUV_toSquareTorus L x)
  have hφ (i : Fin q) : Continuous (φ i) := (hJ i).comp
    (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd))
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ (i : Fin (r+q)) := Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
  let B := referenceUV_bareSpatialVertex (r := r) L hL (M+1) v χ φ
  let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL (M+1) v hv χ φ hφ
  let X := fun i => (⟨∫ z, B i z ∂μ i, (H i).2⟩ : Algebra.even _)
  let C := -nativeUVC3TopBandCovariance L hL top 0 M
  let Y := referenceUV_exponentialPartition (nativeUVIntegration C P) X
  have hV (i : Fin (r+q)) : (X i).val = V i := by
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
    cases k with
    | inl k =>
        change (X (Fin.castAdd q k)).val = V (Fin.castAdd q k)
        rw [show V (Fin.castAdd q k) = _ from Fin.addCases_left k]
        exact referenceUV_bareSpatialVertex_integral_coupling L hL (M+1) v hv hev χ φ k
    | inr k =>
        change (X (Fin.natAdd r k)).val = V (Fin.natAdd r k)
        rw [show V (Fin.natAdd r k) = _ from Fin.addCases_right k]
        have hs := referenceUV_bareSpatialVertex_integral_source (r := r) L hL (M+1) v χ φ
          (fun i => (hφ i).measurable) k
        change (X (Fin.natAdd r k)).val = _ at hs
        simpa only [φ, referenceUV_squareCellLift_quotient] using hs
  have hCoeff :
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
        (referenceUV_formalSourceLog Y) : Algebra.even d) : Algebra d) =
        gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (V i)) := by
    have hconst := nativeUVExponentialPartition_constantCoeff C P X
    rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ hconst _ (Fintype.card (Fin (r+q)))]
    swap
    · rw [Finsupp.degree_eq_sum]
      simp [referenceUV_labelIndex_apply]
    change ((coeff _ (referenceUV_finiteLog _ (_ - 1)) : Algebra.even d) : Algebra d) = _
    rw [nativeUVExponentialPartition_eq_gaussian, referenceUV_gaussianPartitionSeries_log_coeff]
    simp only [hV]
  have hpair := nativeUVC3TopFormalLog_coord_eq_restoredPairings (r := r)
    L hL top 0 M (M+1) (by omega) le_rfl v hv χ φ hφ u j P hT hbound
  dsimp only at hpair
  rw [← hCoeff]
  exact hpair

end TiltedIsing.Impl.Reference
