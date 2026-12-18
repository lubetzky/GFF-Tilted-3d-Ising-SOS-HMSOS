-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionGaussianJets
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # The joint finite Gaussian logarithmic coefficient -/

public section

open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open Grassmann

noncomputable local instance uvGaussianJointTopologicalRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

noncomputable local instance uvGaussianExternalTopologicalRing (d : ℕ) :
    IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance uvGaussianExternalSMul (d : ℕ) : ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

noncomputable local instance uvGaussianJointSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le).continuousSMul

/-- Every joint derivative of a projected finite Gaussian logarithm at a
linear even input is the projected labelled cumulant, with the vacuum
removed by augmentation on the same target algebra. -/
theorem packet9UV_gaussianLog_jointDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n d e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (R : Algebra d →ₐ[ℂ] Algebra e)
    (Y : E →L[ℂ] GaussianExternalAlgebra n d)
    (hcomm : ∀ x y, Commute (Y x) (Y y)) (k : ℕ) (v : Fin k → E) :
    let a := grassmannScalarPart e
    let Z (x : E) := R (externalCovarianceFunctional C (NormedSpace.exp (Y x)))
    let K := R (gaussianCovarianceJointCumulant C (fun i => Y (v i)))
    iteratedFDeriv ℂ k
      (fun x => finiteVolumeConnectedInteraction ((a (Z x))⁻¹ • Z x)) 0 v =
      K - a K • 1 := by
  classical
  intro a Z K
  let ix : Fin (2*n) ⊕ Fin (2*d) ≃ Fin (2*(n+d)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let flat : (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] GeneratorSpace (n+d) :=
    { toFun := fun z i => Sum.elim z.1 z.2 (ix.symm i)
      map_add' := by intro z w; funext i; simp only [Pi.add_apply]; cases ix.symm i <;> rfl
      map_smul' := by intro c z; funext i; simp only [Pi.smul_apply, RingHom.id_apply]; cases ix.symm i <;> rfl }
  let back : GeneratorSpace (n+d) →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d) :=
    { toFun := fun z => (fun i => z (ix (.inl i)), fun j => z (ix (.inr j)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A : GaussianExternalAlgebra n d →ₐ[ℂ] Algebra (n+d) := ExteriorAlgebra.map flat
  let B : Algebra (n+d) →ₐ[ℂ] GaussianExternalAlgebra n d := ExteriorAlgebra.map back
  have hBA : B.comp A = AlgHom.id ℂ (GaussianExternalAlgebra n d) := by
    rw [ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_id]
    congr 1
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> funext i <;> simp [back, flat]
  have hB (x : GaussianExternalAlgebra n d) : B (A x) = x :=
    DFunLike.congr_fun hBA x
  let A' : GaussianExternalAlgebra n d →L[ℂ] Algebra (n+d) :=
    A.toLinearMap.toContinuousLinearMap
  let I : E →L[ℂ] Algebra (n+d) := A'.comp Y
  let F : Algebra (n+d) →L[ℂ] Algebra e :=
    (R.toLinearMap.comp ((externalCovarianceFunctional C).comp B.toLinearMap)).toContinuousLinearMap
  have hcont : Continuous (B : Algebra (n+d) → GaussianExternalAlgebra n d) :=
    B.toLinearMap.continuous_of_finiteDimensional
  have hExp (x : E) : F (NormedSpace.exp (I x)) = Z x := by
    change R (externalCovarianceFunctional C (B (NormedSpace.exp (A (Y x))))) = _
    have hx : A (Y x) ∈ Metric.eball (0 : Algebra (n+d))
        (NormedSpace.expSeries ℂ (Algebra (n+d))).radius := by
      exact (NormedSpace.expSeries_radius_eq_top ℂ (Algebra (n+d))).symm ▸
        edist_lt_top _ _
    have he := NormedSpace.map_exp_of_mem_ball B hcont (A (Y x)) hx
    exact congrArg (fun z => R (externalCovarianceFunctional C z))
      (he.trans (congrArg NormedSpace.exp (hB (Y x))))
  have hF : F 1 = 1 := by
    change R (externalCovarianceFunctional C (B 1)) = 1
    rw [map_one]
    rw [← externalCovarianceFunctional_doubled]
    simp
  let center : Algebra e →ₗ[ℂ] Algebra e :=
    LinearMap.id - (LinearMap.id.smulRight (1 : Algebra e)).comp a
  let W (j : ℕ) := center.compMultilinearMap
    (R.toLinearMap.compMultilinearMap
      ((firstSourceCumulantMultilinear (externalCovarianceFunctional C) (V := Fin j)).compLinearMap
        (fun _ => Y.toLinearMap)))
  have hW (j : ℕ) (u : Fin j → E) :
      W j u = center (R (gaussianCovarianceJointCumulant C (fun i => Y (u i)))) := by
    simp only [W, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      AlgHom.toLinearMap_apply, ContinuousLinearMap.coe_coe, firstSourceCumulantMultilinear_gaussian]
  have hc (j : ℕ) : Continuous (fun u : Fin j → E => W j u) := by
    simp only [hW]
    have hY (i : Fin j) : Continuous (fun u : Fin j → E => Y (u i)) :=
      Y.continuous.comp (continuous_apply i)
    have hCore := referenceUV_gaussianCumulant_continuous_of_words C
      (fun (i : Fin j) (u : Fin j → E) => Y (u i)) hY
    have hR : Continuous (R : Algebra d → Algebra e) :=
      R.toLinearMap.continuous_of_finiteDimensional
    exact center.continuous_of_finiteDimensional.comp (hR.comp hCore)
  let p : FormalMultilinearSeries ℂ E (Algebra e) := fun j =>
    if j ≤ k then (j.factorial : ℂ)⁻¹ • (⟨W j, hc j⟩ : E [×j]→L[ℂ] Algebra e)
    else 0
  have hp (j : ℕ) (hj : j ≤ k) (u : Fin j → E) :
      p j u = (j.factorial : ℂ)⁻¹ • W j u := by
    rw [show p j = _ from ite_eq_left hj]
    rfl
  have hlog (j : ℕ) (x : E) :
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (I x)) j =
        (j.factorial : ℂ)⁻¹ • R
          (gaussianCovarianceJointCumulant C (fun _ : Fin j => Y x)) := by
    rw [firstSourceGaussianRepeatedCumulant_log_coefficient, map_smul, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul,
      firstSourceOrdinaryLogCoefficient_map_algHom]
    congr 1
    ext i
    rw [PowerSeries.coeff_map]
    simp only [F, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_smul, LinearMap.coe_toContinuousLinearMap, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    have hI : I x = A (Y x) := rfl
    rw [hI, map_pow, hB]
  have hpoly : HasFiniteFPowerSeriesOnBall (p.partialSum (k+1)) p 0 (k+1) 1 := by
    apply HasFiniteFPowerSeriesOnBall.mk'
    · intro j hj
      exact ite_eq_right (by omega : ¬ j ≤ k)
    · exact zero_lt_one
    · intro x _
      rw [zero_add]
      rfl
  have hjet := congrArg (fun D : E [×k]→L[ℂ] Algebra e => D v)
    (Packet3.uvSection_gaussianLog_iteratedFDeriv_eq_orders F hF
      I (I.analyticAt 0) (map_zero I) k k le_rfl)
  simp only [hExp] at hjet
  change iteratedFDeriv ℂ k (fun x => finiteVolumeConnectedInteraction ((a (Z x))⁻¹ • Z x)) 0 v = _ at hjet
  rw [hjet]
  have hsum :
      (fun x => ∑ j ∈ Finset.range (k+1),
        let q := firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries F.toLinearMap (I x)) j
        q - a q • 1) = p.partialSum (k+1) := by
    funext x
    rw [FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hp j (by simpa using Finset.mem_range.mp hj), hW, ← map_smul, ← hlog]
    rfl
  rw [hsum]
  refine (hpoly.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace v).trans ?_
  have hterm (σ : Equiv.Perm (Fin k)) :
      p k (fun i => v (σ i)) = (k.factorial : ℂ)⁻¹ • center K := by
    calc
      _ = (k.factorial : ℂ)⁻¹ • W k (fun i => v (σ i)) := hp k le_rfl _
      _ = _ := by
        rw [hW]
        exact congrArg (fun x => (k.factorial : ℂ)⁻¹ • center (R x))
          (referenceUV_gaussianCovarianceJointCumulant_equiv C
            (fun i => Y (v i)) (fun i j => hcomm (v i) (v j)) σ)
  calc
    _ = ∑ _ : Equiv.Perm (Fin k), (k.factorial : ℂ)⁻¹ • center K :=
      Finset.sum_congr rfl fun σ _ => hterm σ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_inv_cancel₀ hk, one_smul]
      rfl

end TiltedIsing.Impl.RG.Weak51
