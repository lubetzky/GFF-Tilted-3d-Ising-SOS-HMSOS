-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorScalarNormalOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorTaylorExhaustion
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorTaylorExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic

/-! # From signed scalar arity bounds to full retained log orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Grassmann Metric Set
open scoped FirstSourceGaussianBanach

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

/-- Augmentation of a retained log coefficient equals the scalar
coefficient for the very same activity and covariance. -/
theorem scalarPart_gaussianLogOrder {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (U : Algebra n) (d : ℕ) :
    let L := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap
    grassmannScalarPart m (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries L U) d) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional C) U) d := by
  intro L
  let a : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  rw [grassmannScalarPart_eq_augmentation]
  change a (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries L U) d) = _
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext j
  simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  apply congrArg (((j.factorial : ℂ)⁻¹) • ·)
  have h := physicalTorusShellMoment_scalar C LinearMap.id P (U ^ j)
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply, grassmannScalarPart_eq_augmentation] at h
  exact h

private theorem momentOrderEnvelope {I A B : Type*}
    [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B]
    (F : A →L[ℂ] B) (U : I → A) (D : ℝ) (hD : 0 ≤ D) (hU : ∀ i, ‖U i‖ ≤ D) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ d, 0 ≤ M d) ∧
      ∀ i d, ‖PowerSeries.coeff d (firstSourceExternalMomentSeries F.toLinearMap (U i))‖ ≤ M d := by
  let M (d : ℕ) := ‖F‖ * (D^d / (d.factorial : ℝ))
  refine ⟨M, (NormedSpace.expSeries_div_summable D).mul_left ‖F‖,
    fun d => mul_nonneg (norm_nonneg F) (div_nonneg (pow_nonneg hD d) (Nat.cast_nonneg _)), ?_⟩
  intro i d
  have hpow := (norm_pow_le (U i) d).trans (pow_le_pow_left₀ (norm_nonneg _) (hU i) d)
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe,
    ← F.map_smul]
  refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg F))
  calc
    _ ≤ ‖((d.factorial : ℂ)⁻¹)‖ * ‖U i ^ d‖ := norm_smul_le _ _
    _ ≤ _ := by
      rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The moments of a bounded family of inputs have the factorial
envelope of the exponential. A summable envelope on the scalar log
orders gives a summable envelope in the retained exterior algebra. -/
theorem normalGaussianLogOrders_of_scalar
    {I : Type*} {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (U : I → Algebra n)
    (D : ℝ) (hD : 0 ≤ D) (hU : ∀ i, ‖U i‖ ≤ D)
    (S : ℕ → ℝ) (hS : Summable S) (hSn : ∀ d, 0 ≤ S d)
    (hScalar : ∀ i d, ‖firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional C) (U i)) d‖ ≤ S d) :
    let L := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap
    ∃ B : ℕ → ℝ, Summable B ∧
      ∀ i d, ‖firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries L (U i)) d‖ ≤ B d := by
  intro L
  let F : Algebra n →L[ℂ] Algebra m := L.toContinuousLinearMap
  let f i := firstSourceExternalMomentSeries L (U i)
  obtain ⟨M, hM, hMn, hMbound⟩ := @momentOrderEnvelope I (Algebra n) (Algebra m)
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalOne n)
    (FirstSourceGaussianBanach.externalAlgebra n) (FirstSourceGaussianBanach.externalRing m)
    (FirstSourceGaussianBanach.externalAlgebra m) F U D hD hU
  have h0 (i : I) : PowerSeries.coeff 0 (f i) = 1 := by
    have hL : L 1 = 1 := by
      change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod P) 1) = 1
      rw [map_one]
      simp [← externalCovarianceFunctional_doubled]
    simp [f, firstSourceExternalMomentSeries, hL]
  have hSbound i d : ‖grassmannScalarPart m (firstSourceOrdinaryLogCoefficient (f i) d)‖ ≤ S d := by
    rw [show f i = firstSourceExternalMomentSeries L (U i) from rfl,
      scalarPart_gaussianLogOrder C P]
    exact hScalar i d
  exact normalLogOrders_of_scalar f h0 M S hM hS hMn hSn hMbound hSbound

/-- At a regular shell, a signed sum at each actual scalar arity and a
joint scalar row envelope pay for convergence of the full retained
log orders on the same closed source ball. -/
theorem normalShellLogOrders_of_scalarRows
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {R : ℝ} {I : ℕ → Type*} (v : CoefficientRgFiniteSource E → (Σ d, I d) → ℂ)
    (hZ : AnalyticOnNhd ℂ Z (closedBall 0 R))
    (hVac : ∀ X ∈ closedBall (0 : CoefficientRgFiniteSource E) R,
      grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0)
    (hEnvelope : ScalarArityEnvelope v R)
    (hRows : ∀ X, ‖X‖ ≤ R → ∀ d, HasSum (fun i : I d => v X ⟨d,i⟩)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1))
        (preparedInteraction G A V Z k X)) d)) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ d X, X ∈ closedBall 0 R →
      ‖physicalShellLogOrder G A V k (preparedInteraction G A V Z k X) d‖ ≤ B d := by
  let s := closedBall (0 : CoefficientRgFiniteSource E) R
  let W := preparedInteraction G A V Z k
  have hW : ContinuousOn W s :=
    (show AnalyticOnNhd ℂ W s from fun X hX =>
      preparedInteraction_analyticAt_of_vacuum G A V Z k X (hZ X hX) (hVac X hX)).continuousOn
  have sourceProper : ProperSpace (CoefficientRgFiniteSource E) := FiniteDimensional.proper ℂ _
  obtain ⟨D, hD⟩ := ((isCompact_closedBall (0 : CoefficientRgFiniteSource E) R).image_of_continuousOn
    hW).isBounded.subset_closedBall 0
  obtain ⟨b, hb, hBound⟩ := hEnvelope
  let S d := ∑' i : I d, (b ⟨d,i⟩ : ℝ)
  have hs := (summable_sigma_of_nonneg (f := fun i => (b i : ℝ)) (fun _ => by positivity)).mp hb
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let P := G.projection (physicalNativeShellChart A) (k+1)
  obtain ⟨B, hB, hOrder⟩ := normalGaussianLogOrders_of_scalar C P (fun X : s => W X)
    (max 0 D) (le_max_left _ _) (fun X => (mem_closedBall_zero_iff.mp (hD ⟨X, X.property, rfl⟩)).trans
      (le_max_right _ _))
    S hs.2 (fun _ => tsum_nonneg fun _ => by positivity) (fun X d => by
      have hX := mem_closedBall_zero_iff.mp X.property
      rw [← (hRows X hX d).tsum_eq]
      have hb' := (hs.1 d).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hBound X hX ⟨d,i⟩)
      exact (norm_tsum_le_tsum_norm hb').trans
        (hb'.tsum_le_tsum (fun i => hBound X hX ⟨d,i⟩) (hs.1 d)))
  exact ⟨B, hB, fun d X hX => hOrder ⟨X,hX⟩ d⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
