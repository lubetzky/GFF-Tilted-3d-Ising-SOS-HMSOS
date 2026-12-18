-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityLogNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteInsertionAnalytic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Analysis.SpecialFunctions.Exponential
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLinearBound
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import Mathlib.Tactic

/-! # Absolute native field order mass on a finite source ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical FirstSourceGaussianBanach NNReal

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

private theorem physicalActivityMoments_normMass_le
    {A B : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B]
    (M : A →ₗ[ℂ] B) (X : A) (R K : ℝ) (hR : ‖X‖ ≤ R) (hK : 0 ≤ K)
    (hM : ∀ x, ‖M x‖ ≤ K * ‖x‖) :
    let f := firstSourceExternalMomentSeries M X
    Summable (fun n => ‖PowerSeries.coeff n f‖) ∧
      (∑' n, ‖PowerSeries.coeff n f‖) ≤ K * Real.exp R := by
  intro f
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  let g n := R^n / (n.factorial : ℝ)
  have hg : Summable g := NormedSpace.expSeries_div_summable R
  have hle (n : ℕ) : ‖PowerSeries.coeff n f‖ ≤ K * g n := by
    have hn : PowerSeries.coeff n f = M (((n.factorial : ℂ)⁻¹) • X^n) := by
      simp [f,firstSourceExternalMomentSeries,map_smul]
    rw [hn]
    refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simp only [g,norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_pow_le X n).trans (pow_le_pow_left₀ (norm_nonneg _) hR n))
      (by positivity)
  have h := (hg.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨h,(h.tsum_le_tsum hle (hg.mul_left K)).trans_eq ?_⟩
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The scalar part of each native field order is the vacuum order
on its original site Gaussian. -/
theorem physicalTorusUVSiteFieldLogOrder_scalar_eq_vacuumOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (j : Fin 2) (k : ℕ) :
    grassmannScalarPart G.modes (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j k) =
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out X j k := by
  unfold physicalTorusUVSiteFieldLogOrder physicalTorusUVSiteLogOrder
  rw [grassmannScalarPart_eq_augmentation]
  change ExteriorAlgebra.algebraMapInv (firstSourceOrdinaryLogCoefficient _ _) = _
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 2
  ext n
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist
    (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E X)
  have h := physicalTorusShellMoment_scalar (physicalTorusUVEffectiveSiteCovariance G S O cut r out j)
    LinearMap.id (physicalTorusUVRetainedSiteMap G S O cut r out j) (V^n)
  simpa only [grassmannScalarPart_eq_augmentation,finiteVolumeShellMoment,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, ExteriorAlgebra.map_id, AlgHom.id_apply] using
    congrArg (fun z : ℂ => ((n.factorial : ℂ)⁻¹) • z) h

/-- A common scalar-order mass on the source ball gives a finite
full-order mass on that same ball at each finite grid. This auxiliary
convergence bound does not enter the absolute winding estimate. -/
theorem physicalTorusUVSiteFieldLogOrder_circleMass_of_scalar
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (j : Fin 2)
    {R : ℝ} (hR : 0 < R) (B : ℝ) (hB : 0 ≤ B)
    (hVac : ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R →
      Summable (fun k => ‖physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out X j k‖) ∧
      (∑' k, ‖physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out X j k‖) ≤ B) :
    ∃ A : ℝ, ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ R →
      Summable (fun k => ‖physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j k‖) ∧
      (∑' k, ‖physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j k‖) ≤ A := by
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let V X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J
    (torusFirstStepProjectSources T E X)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
  let L := physicalTorusUVRetainedSiteMap G S O cut r out j
  let M := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap
  obtain ⟨K,hK,hM⟩ := linearMap_norm_le_of_continuous_and_smul_le M M.toContinuousLinearMap.continuous
    (FirstSourceGaussianBanach.externalAlgebra _).norm_smul_le
  have hV : Continuous V := continuous_iff_continuousAt.mpr fun X =>
    (physicalTorusUVBareSiteInsertion_analyticAt F β ξ hT cut G.twist J X).continuousAt
  obtain ⟨X₀,hX₀,hmax⟩ := (isCompact_closedBall (0 : CoefficientRgFiniteSource E) R).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self hR.le⟩ hV.norm.continuousOn
  let A := K * Real.exp ‖V X₀‖
  refine ⟨B + ∑ q ∈ Finset.range (Module.finrank ℂ (GeneratorSpace G.modes)+1),
    ‖(((-1 : ℂ)^(q-1))/(q : ℂ))‖ * (Real.exp B * A + 1)^q,?_⟩
  intro X hX
  have hVnorm : ‖V X‖ ≤ ‖V X₀‖ := hmax (by simpa only [Metric.mem_closedBall,dist_zero_right] using hX)
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hfM := @physicalActivityMoments_normMass_le (Algebra n) (Algebra G.modes)
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalOne n)
    (FirstSourceGaussianBanach.externalAlgebra n) (FirstSourceGaussianBanach.externalRing G.modes)
    (FirstSourceGaussianBanach.externalAlgebra G.modes) M (V X) _ K hVnorm hK.le hM
  let f := firstSourceExternalMomentSeries M (V X)
  have h₀ : PowerSeries.coeff 0 f = 1 := by
    simp only [f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, one_smul]
    change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod L) 1) = 1
    simp [← externalCovarianceFunctional_doubled]
  obtain ⟨hs,hBmass⟩ := hVac X hX
  have he (k : ℕ) :
      grassmannScalarPart G.modes (firstSourceOrdinaryLogCoefficient f k) =
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out X j k :=
    physicalTorusUVSiteFieldLogOrder_scalar_eq_vacuumOrder F β ξ hT G S O cut r out X j k
  exact physicalActivity_logNormMass_le_of_scalar f h₀ hfM.1 A B (by positivity) hB hfM.2
    (by simpa only [he] using hs) (by simpa only [he] using hBmass)

end TiltedIsing.Impl.RG.Packet3

