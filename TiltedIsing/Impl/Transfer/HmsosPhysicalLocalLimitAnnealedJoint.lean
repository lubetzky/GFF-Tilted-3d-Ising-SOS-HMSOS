-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalTilingClassLaw
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointInput
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowSeparation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Annealed locality of the actual HMSOS diagonal law

The exact-sector tiling-class law is the averaging measure for the
conditional estimates of Proposition 6.16 [`prop:hmsos-conditional-locality`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising.ContourGas
open scoped Classical ENNReal Topology
noncomputable section

/-- Comparing the two integrals requires only comparison at the atoms
of the exact physical reference marginal. -/
theorem hmsosJointReferenceIntegral_le_tilingClassIntegral {n a b : ℕ+}
    (β : ℝ) (hβ : 0 < β)
    (f : ((HexVertex × HexVertex) → Bool) → ℝ)
    (g : HmsosPeriodicTilingClass n a b → ℝ)
    (h : ∀ M : RootingVolumeTorusTiling n a b,
      f (hmsosPhysicalReferenceEdgeField M) ≤
        g (Quotient.mk _ (physicalHmsosMatchingReference M))) :
    (∫ x, f x ∂((physicalPalmDiagonalMeasure β
      (hmsosReferenceFiberObservationSystem n a b)).map Prod.fst)) ≤
      ∫ q, g q ∂hmsosPhysicalTilingClassMeasure β n a b := by
  let : Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
  rw [hmsosJointReferenceMarginal_eq_sector β hβ, hmsosPhysicalTilingClassMeasure,
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top),
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype, tsum_fintype]
  exact Finset.sum_le_sum fun M _ =>
    mul_le_mul_of_nonneg_left (h M) ENNReal.toReal_nonneg

/-- Finite-volume TV averaging on the class law. The first source clause
controls every complete-fiber conditional. The third clause averages the
same error over the actual tilings. The normalized cutoff comparison
identifies the approximating law on the common reference patch. -/
theorem hmsosJointLimitConditional_annealed_of_sourceBounds {n a b : ℕ+}
    (β : ℝ) (hβ : 0 < β) (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hloc : hmsosConditionalLocalityBetaThreshold ≤ β) (hR : 2 ≤ historyRadius β)
    (W : Finset (Finset HexVertex)) (o : HexVertex) (r : ℕ)
    (C c : ℝ) (hC : 0 ≤ C)
    (hcut : ∀ M : RootingVolumeTorusTiling n a b,
      let φ := physicalHmsosMatchingReference M
      let x := hmsosPhysicalReferenceEdgeField M
      hmsosRawFiniteTilingJointKernel β W o r ((hmsosRawRadiusPatchEdges o r).restrict x) =
        ((hmsosRadiusTruncatedStatePMF_of_summable β φ
          (hmsosPlanarTriangleProjection n a b o) r
          ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hloc⟩).map
          (fun s (A : W) => hmsosFaithfulObservation φ s.val A.val)).toMeasure)
    (hpoint : ∀ M : RootingVolumeTorusTiling n a b,
      let φ := physicalHmsosMatchingReference M
      let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hloc
      let A := (hmsosJointWindowUnion W).image (hmsosPlanarTriangleProjection n a b)
      hmsosAllowedFamilyTV (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hs)
        (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ (hmsosPlanarTriangleProjection n a b o)
          r ⟨β, le_rfl, hs⟩) (hmsosPeriodicMarkedDefectView φ A) ≤
        C * hmsosConditionalLocalityError β c hR A r φ)
    (haverage : let μ := hmsosPhysicalTilingClassMeasure β n a b
      let A := (hmsosJointWindowUnion W).image (hmsosPlanarTriangleProjection n a b)
      (∫ q, hmsosConditionalLocalityTilingError β c hR A r q ∂μ) ≤
        2 * (A.card : ℝ) * (Real.exp (-c * β * r / historyBudget β) +
          hmsosTilingWitnessAlpha β hR μ (c * historyRadius β * r))) :
    let A := (hmsosJointWindowUnion W).image (hmsosPlanarTriangleProjection n a b)
    let μ := hmsosPhysicalTilingClassMeasure β n a b
    let ν := sourceJointSwappedLaw β hβ n a b
    (∫ p : HmsosCommonDecoration × ((HexVertex × HexVertex) → Bool), jointLimitTV (jointLimitConditional (ν : Measure _) W p.2)
      (hmsosRawFiniteTilingJointKernel β W o r ((hmsosRawRadiusPatchEdges o r).restrict p.2))
      ∂(ν : Measure _)) ≤
      4 * C * (A.card : ℝ) * (Real.exp (-c * β * r / historyBudget β) +
        hmsosTilingWitnessAlpha β hR μ (c * historyRadius β * r)) := by
  dsimp only
  let A := (hmsosJointWindowUnion W).image (hmsosPlanarTriangleProjection n a b)
  let μ := hmsosPhysicalTilingClassMeasure β n a b
  let P := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n a b)
  let : IsProbabilityMeasure P := physicalPalmDiagonalMeasure_probability β hβ (hmsosReferenceFiberObservationSystem n a b)
  let ν := P.map Prod.swap
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let K := hmsosRawFiniteTilingJointKernel β W o r
  let B := hmsosRawRadiusPatchEdges o r
  let tv x := jointLimitTV (jointLimitConditional ν W x) (K (B.restrict x))
  have htv : Measurable tv := by
    unfold tv jointLimitTV
    exact Measurable.tsum fun u =>
      (((Kernel.measurable_coe _ (measurableSet_singleton u)).ennreal_toReal).sub
        (((Kernel.measurable_coe K (measurableSet_singleton u)).comp
          (Finset.measurable_restrict B)).ennreal_toReal)).abs
  have hbase : ν.map Prod.snd = P.map Prod.fst :=
    Measure.map_map measurable_snd measurable_swap
  let E := hmsosConditionalLocalityTilingError β c hR A r
  change (∫ p, tv p.2 ∂ν) ≤ _
  rw [← integral_map_of_stronglyMeasurable measurable_snd htv.stronglyMeasurable, hbase]
  calc
    _ ≤ ∫ q, (2 * C) * E q ∂μ := by
      apply hmsosJointReferenceIntegral_le_tilingClassIntegral β hβ
      intro M
      have h := hmsosFaithfulFiber_jointTV_of_markedBound β (physicalHmsosMatchingReference M)
        (hmsosPlanarTriangleProjection n a b o) r hloc W (hmsosJointWindowUnion W)
        (fun A hA => hmsosJointWindow_subset_union W ⟨A,hA⟩) _ (hpoint M)
      unfold tv K B
      rw [hmsosJointLimitConditional_eq_fiber β hβ hnorm M W, hcut M]
      refine h.trans_eq ?_
      change 2 * (C * hmsosConditionalLocalityError β c hR A r (physicalHmsosMatchingReference M)) =
        2 * C * hmsosConditionalLocalityError β c hR A r (physicalHmsosMatchingReference M)
      ring
    _ = (2 * C) * ∫ q, E q ∂μ := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left haverage (show 0 ≤ 2 * C by positivity)
      convert h using 1
      ring

/-- The conditional covariance of the actual finite-volume law is bounded
by the same class error as the TV approximation, with the two observable
norms. The windows may be arbitrary finite vectors of full lists. -/
theorem hmsosJointLimitConditional_covariance_of_sourceBounds {n a b : ℕ+}
    (β : ℝ) (hβ : 0 < β) (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hloc : hmsosConditionalLocalityBetaThreshold ≤ β) (hR : 2 ≤ historyRadius β)
    (U V : Finset (Finset HexVertex)) (r : ℕ) (C c M N : ℝ)
    (hCMN : 0 ≤ C * M * N)
    (f : (U → HmsosCommonMarkedList) → ℝ) (g : (V → HmsosCommonMarkedList) → ℝ)
    (hf : ∀ L, |f L| ≤ M) (hg : ∀ L, |g L| ≤ N)
    (hpoint : ∀ T : RootingVolumeTorusTiling n a b,
      let φ := physicalHmsosMatchingReference T
      let D := hmsosPeriodicMarkedDefectCarrier φ
      let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
        (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hloc)
      let A := (hmsosJointWindowUnion U).image (hmsosPlanarTriangleProjection n a b)
      let B := (hmsosJointWindowUnion V).image (hmsosPlanarTriangleProjection n a b)
      ∀ F G : Finset D.Carrier → ℝ,
        ObservableOn (G := D)
          (hmsosPeriodicMarkedDefectWindowTypes φ A) F →
        ObservableOn (G := D)
          (hmsosPeriodicMarkedDefectWindowTypes φ B) G →
        (∀ X : GasAllowedFamily (G := D) Set.univ, |F X.val.val| ≤ M) →
        (∀ X : GasAllowedFamily (G := D) Set.univ, |G X.val.val| ≤ N) →
        |expectation π (fun X => F X * G X) -
          expectation π F *
            expectation π G| ≤
          C * M * N * hmsosConditionalLocalityError β c hR A r φ)
    (haverage : let μ := hmsosPhysicalTilingClassMeasure β n a b
      let A := (hmsosJointWindowUnion U).image (hmsosPlanarTriangleProjection n a b)
      (∫ q, hmsosConditionalLocalityTilingError β c hR A r q ∂μ) ≤
        2 * (A.card : ℝ) * (Real.exp (-c * β * r / historyBudget β) +
          hmsosTilingWitnessAlpha β hR μ (c * historyRadius β * r))) :
    let μ := hmsosPhysicalTilingClassMeasure β n a b
    let A := (hmsosJointWindowUnion U).image (hmsosPlanarTriangleProjection n a b)
    let ν := sourceJointSwappedLaw β hβ n a b
    (∫ p : HmsosCommonDecoration × ((HexVertex × HexVertex) → Bool), |jointLimitCovariance (jointLimitSurfaceConditional (ν : Measure _) p.2)
      (fun X => f (U.restrict X)) (fun X => g (V.restrict X))| ∂(ν : Measure _)) ≤
      2 * C * M * N * (A.card : ℝ) * (Real.exp (-c * β * r / historyBudget β) +
        hmsosTilingWitnessAlpha β hR μ (c * historyRadius β * r)) := by
  dsimp only
  let A := (hmsosJointWindowUnion U).image (hmsosPlanarTriangleProjection n a b)
  let μ := hmsosPhysicalTilingClassMeasure β n a b
  let P := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n a b)
  let := physicalPalmDiagonalMeasure_probability β hβ (hmsosReferenceFiberObservationSystem n a b)
  let ν := P.map Prod.swap
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let f' (X : HmsosCommonDecoration) := f (U.restrict X)
  let g' (X : HmsosCommonDecoration) := g (V.restrict X)
  let K := jointLimitSurfaceConditional ν
  let cov x := |jointLimitCovariance (K x) f' g'|
  have hmf : Measurable f' := (measurable_of_countable f).comp (Finset.measurable_restrict U)
  have hmg : Measurable g' := (measurable_of_countable g).comp (Finset.measurable_restrict V)
  have hmc : Measurable cov := by
    apply continuous_abs.measurable.comp
    exact ((hmf.mul hmg).stronglyMeasurable.integral_kernel (κ := K)).measurable.sub
      ((hmf.stronglyMeasurable.integral_kernel (κ := K)).measurable.mul
        (hmg.stronglyMeasurable.integral_kernel (κ := K)).measurable)
  have hbase : ν.map Prod.snd = P.map Prod.fst :=
    Measure.map_map measurable_snd measurable_swap
  let E := hmsosConditionalLocalityTilingError β c hR A r
  change (∫ p, cov p.2 ∂ν) ≤ _
  rw [← integral_map_of_stronglyMeasurable measurable_snd hmc.stronglyMeasurable, hbase]
  calc
    _ ≤ ∫ q, (C * M * N) * E q ∂μ := by
      apply hmsosJointReferenceIntegral_le_tilingClassIntegral β hβ
      intro T
      unfold cov K
      rw [hmsosJointLimitSurfaceConditional_eq_fiber β hβ hnorm T]
      exact hmsosFaithfulFiber_jointCovariance_of_markedBound β (physicalHmsosMatchingReference T)
        hloc (hmsosJointWindowUnion U) (hmsosJointWindowUnion V) U V
        (fun W hW => hmsosJointWindow_subset_union U ⟨W,hW⟩)
        (fun W hW => hmsosJointWindow_subset_union V ⟨W,hW⟩) f g M N _ hf hg (hpoint T)
    _ = (C * M * N) * ∫ q, E q ∂μ := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left haverage hCMN
      convert h using 1
      ring

end
end TiltedIsing.Impl.Transfer
end
