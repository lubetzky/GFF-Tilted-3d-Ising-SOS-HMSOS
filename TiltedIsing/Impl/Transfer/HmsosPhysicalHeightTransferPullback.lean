-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDistributionPullback
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeReferenceCoordinateProposition

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! # Physical height as the image under the reference-coordinate pullback

The action on distributions modulo constants is the continuous linear pullback
`T ↦ (F ↦ T(F ∘ A))`. The Jacobian factor in the source's distributional convention is already
encoded by this test-side formula. It transports probability laws by the continuous mapping
theorem, and transforms the logarithmic GFF covariance into the source amplitude
`σ / |det A|` and coordinate map `A.symm.trans L` (the paper,
Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]).

The law statement here is on smooth-test distributions. The existing local Sobolev field carrier
also stores rectangle sine coefficients; a whole-rectangle coefficient transport for a general
linear `A` requires its parallelogram restriction map, so it is not silently identified with this
pairing-space result.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open scoped ContDiff

instance : MeasurableSpace HmsosDistributionPairings := borel _

instance : BorelSpace HmsosDistributionPairings := ⟨rfl⟩

private theorem hmsos_integral_linearEquiv_comp
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f (A x) =
      |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2))|⁻¹ * ∫ x, f x := by
  let Ac : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toContinuousLinearEquiv
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    Ac.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det A)
  have hmap : Measure.map e volume =
      ENNReal.ofReal |(LinearMap.det
        (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2)))⁻¹| • volume := by
    simpa [e, Ac] using
      (MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) hdet)
  calc
    ∫ x, f (A x) = ∫ y, f y ∂Measure.map e volume := by
      exact (MeasureTheory.integral_map_equiv e f).symm
    _ = ∫ y, f y ∂(ENNReal.ofReal |(LinearMap.det
          (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 2)))⁻¹| • volume) := by rw [hmap]
    _ = |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2))|⁻¹ * ∫ y, f y := by
      rw [MeasureTheory.integral_smul_measure]
      simp [abs_inv]

private theorem hmsos_integral_double_linearEquiv_comp
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, ∫ y, f (A x) (A y) =
      |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2))|⁻¹ ^ 2 * ∫ x, ∫ y, f x y := by
  let c := |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2))|⁻¹
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ y, f (A x) (A y) = c * ∫ y, f (A x) y := by
    simpa [c] using hmsos_integral_linearEquiv_comp A (f (A x))
  calc
    ∫ x, ∫ y, f (A x) (A y) =
        ∫ x, c * ∫ y, f (A x) y := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hinner x
    _ = c * ∫ x, ∫ y, f (A x) y := by rw [integral_const_mul]
    _ = c * (c * ∫ x, ∫ y, f x y) := by
      rw [hmsos_integral_linearEquiv_comp A (fun x => ∫ y, f x y)]
    _ = |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2))|⁻¹ ^ 2 * ∫ x, ∫ y, f x y := by
      dsimp [c]
      ring

/-- The source GFF covariance transforms under the distributional pullback. The two Jacobians
produce the factor `|det A|⁻²`, and the logarithmic kernel composes with `A⁻¹`. -/
theorem hmsos_gffCovariance_pullback
    (σ : ℝ)
    (L A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f g : HmsosSmoothTest) :
    TiltedIsing.gffCovariance σ L
        (hmsosPullbackSmoothTest A f).1 (hmsosPullbackSmoothTest A g).1 =
      TiltedIsing.gffCovariance
        (σ / |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2))|)
        (A.symm.trans L) f.1 g.1 := by
  let h (x y : EuclideanSpace ℝ (Fin 2)) :=
    f.1 x * g.1 y * (-(2 * Real.pi)⁻¹ *
      Real.log ‖(A.symm.trans L) x - (A.symm.trans L) y‖)
  have hcompose (x y : EuclideanSpace ℝ (Fin 2)) :
      h (A x) (A y) = f.1 (A x) * g.1 (A y) *
        (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖) := by
    simp [h, LinearEquiv.trans_apply]
  have hint :
      ∫ x, ∫ y, f.1 (A x) * g.1 (A y) *
          (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖) =
        |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2))|⁻¹ ^ 2 *
          ∫ x, ∫ y, f.1 x * g.1 y *
            (-(2 * Real.pi)⁻¹ * Real.log ‖(A.symm.trans L) x -
              (A.symm.trans L) y‖) := by
    calc
      _ = ∫ x, ∫ y, h (A x) (A y) := by
        apply integral_congr_ae
        filter_upwards [] with x
        apply integral_congr_ae
        filter_upwards [] with y
        exact (hcompose x y).symm
      _ = |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 2))|⁻¹ ^ 2 * ∫ x, ∫ y, h x y :=
          hmsos_integral_double_linearEquiv_comp A h
      _ = _ := by rfl
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det A)
  have habs : |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))| ≠ 0 := abs_ne_zero.mpr hdet
  change σ ^ 2 *
      (∫ x, ∫ y, f.1 (A x) * g.1 (A y) *
        (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖)) =
    (σ / |LinearMap.det
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))|) ^ 2 *
      (∫ x, ∫ y, f.1 x * g.1 y *
        (-(2 * Real.pi)⁻¹ * Real.log ‖(A.symm.trans L) x -
          (A.symm.trans L) y‖))
  rw [hint]
  field_simp [habs]
  <;> ring

/-- The covariance change-of-coordinates calculation does not require smoothness of the tests.
This form applies to zero-extended physical rectangle modes (which are Lipschitz but generally
not smooth at the rectangle boundary), and is the covariance identity used in the direct
finite-dimensional route to physical rectangles (the paper,
Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]). -/
theorem hmsos_gffCovariance_pullback_function
    (σ : ℝ)
    (L A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    TiltedIsing.gffCovariance σ L
        (fun x => f (A x)) (fun x => g (A x)) =
      TiltedIsing.gffCovariance
        (σ / |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2))|)
        (A.symm.trans L) f g := by
  let h (x y : EuclideanSpace ℝ (Fin 2)) :=
    f x * g y * (-(2 * Real.pi)⁻¹ *
      Real.log ‖(A.symm.trans L) x - (A.symm.trans L) y‖)
  have hcompose (x y : EuclideanSpace ℝ (Fin 2)) :
      h (A x) (A y) = f (A x) * g (A y) *
        (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖) := by
    simp [h, LinearEquiv.trans_apply]
  have hint :
      ∫ x, ∫ y, f (A x) * g (A y) *
          (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖) =
        |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2))|⁻¹ ^ 2 *
          ∫ x, ∫ y, f x * g y *
            (-(2 * Real.pi)⁻¹ * Real.log ‖(A.symm.trans L) x -
              (A.symm.trans L) y‖) := by
    calc
      _ = ∫ x, ∫ y, h (A x) (A y) := by
        apply integral_congr_ae
        filter_upwards [] with x
        apply integral_congr_ae
        filter_upwards [] with y
        exact (hcompose x y).symm
      _ = |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 2))|⁻¹ ^ 2 * ∫ x, ∫ y, h x y :=
          hmsos_integral_double_linearEquiv_comp A h
      _ = _ := by rfl
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det A)
  have habs : |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))| ≠ 0 := abs_ne_zero.mpr hdet
  change σ ^ 2 *
      (∫ x, ∫ y, f (A x) * g (A y) *
        (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖)) =
    (σ / |LinearMap.det
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))|) ^ 2 *
      (∫ x, ∫ y, f x * g y *
        (-(2 * Real.pi)⁻¹ *
          Real.log ‖(A.symm.trans L) x - (A.symm.trans L) y‖))
  rw [hint]
  field_simp [habs]

/-- The printed reference coordinate map has determinant `ρ₃`. This is the operator form of
`det A=ρ₃` from Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem hmsosPhysicalCoordinateMap_det
    (L : StationaryErgodicLozengeLaw)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A) :
    LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = lozengeOrientationDensity L 2 := by
  let ob := EuclideanSpace.basisFun (Fin 2) ℝ
  let b := ob.toBasis
  have hmatrix : LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = coordinateChangeReferenceMatrix L := by
    ext i j
    have hentry := hA (EuclideanSpace.basisFun (Fin 2) ℝ j) i
    fin_cases i <;> fin_cases j
    all_goals
      simpa [LinearMap.toMatrix_apply, b, ob,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        coordinateChangeReferenceMatrix, HmsosPhysicalCoordinateMap] using hentry
  rw [← LinearMap.det_toMatrix b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2)), hmatrix]
  exact coordinateChangeReferenceMatrix_det L

/-- Reference-coordinate covariance in the source's exact `ρ₃` normalization. -/
theorem hmsos_reference_gffCovariance_pullback
    (L : StationaryErgodicLozengeLaw)
    (σ : ℝ)
    (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A)
    (f g : HmsosSmoothTest) :
    TiltedIsing.gffCovariance σ Ld
        (hmsosPullbackSmoothTest A f).1 (hmsosPullbackSmoothTest A g).1 =
      TiltedIsing.gffCovariance
        (σ / lozengeOrientationDensity L 2)
        (A.symm.trans Ld) f.1 g.1 := by
  have hdet := hmsosPhysicalCoordinateMap_det L A hA
  have hrho : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  simpa [hdet, abs_of_pos hrho] using
    hmsos_gffCovariance_pullback σ Ld A f g

/-- The source-normalized covariance identity for arbitrary test functions, including the
physical rectangle modes used in the direct fidi argument. -/
theorem hmsos_reference_gffCovariance_pullback_function
    (L : StationaryErgodicLozengeLaw)
    (σ : ℝ)
    (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    TiltedIsing.gffCovariance σ Ld
        (fun x => f (A x)) (fun x => g (A x)) =
      TiltedIsing.gffCovariance
        (σ / lozengeOrientationDensity L 2)
        (A.symm.trans Ld) f g := by
  have hdet := hmsosPhysicalCoordinateMap_det L A hA
  have hrho : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  simpa [hdet, abs_of_pos hrho] using
    hmsos_gffCovariance_pullback_function σ Ld A f g

/-- The physical limit law is the pushforward of the diagonal limit law by the distributional
pullback `F ↦ F ∘ A`. This is the realization-level map for smooth integral-zero pairings. -/
noncomputable def hmsosPhysicalReferenceLimitLaw
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ν : ProbabilityMeasure HmsosDistributionPairings) :
    ProbabilityMeasure HmsosDistributionPairings :=
  ν.map (hmsosDistributionPullback A)

/-- Continuous mapping theorem for the physical pullback: convergence of diagonal field laws on
the smooth-test distribution space gives convergence to the image law. -/
theorem hmsos_physical_height_pullback_tendsto
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (νs : ℕ → ProbabilityMeasure HmsosDistributionPairings)
    (ν : ProbabilityMeasure HmsosDistributionPairings)
    (hν : Filter.Tendsto νs atTop (𝓝 ν)) :
    Filter.Tendsto (fun n => hmsosPhysicalReferenceLimitLaw A (νs n)) atTop
      (𝓝 (hmsosPhysicalReferenceLimitLaw A ν)) := by
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs ν hν
    (hmsosDistributionPullback A).continuous

/-- The smooth-test distribution represented by a realization in the existing local field
carrier. This forgets no smooth pairing; the rectangle observations remain part of the original
field realization. -/
def hmsosLocalSobolevFieldDistribution {s : ℝ} {η : HmsosUnitTest}
    (g : HmsosLocalSobolevField s η) : HmsosDistributionPairings :=
  fun f => g.pairing f.1

/-- The map from the joint local field carrier to its smooth-test distribution is continuous
for the induced joint topology. -/
theorem continuous_hmsosLocalSobolevFieldDistribution (s : ℝ) (η : HmsosUnitTest) :
    Continuous (@hmsosLocalSobolevFieldDistribution s η) := by
  apply continuous_pi
  intro f
  exact continuous_hmsosLocalSobolevPairing s η f.1

/-- The test-distribution law of the physical image of a local diagonal field law. The image is
first read from the existing compatible local field realization, then pulled back by `A`. -/
noncomputable def hmsosPhysicalImageOfLocalFieldLaw
    {s : ℝ} {η : HmsosUnitTest}
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ν : ProbabilityMeasure (HmsosLocalSobolevField s η)) :
    ProbabilityMeasure HmsosDistributionPairings :=
  hmsosPhysicalReferenceLimitLaw A (ν.map hmsosLocalSobolevFieldDistribution)

/-- Continuous mapping theorem starting from the existing local field laws. This proves
convergence of their physical smooth-test distributional images. -/
theorem hmsos_physical_image_of_local_field_tendsto
    {s : ℝ} {η : HmsosUnitTest}
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (νs : ℕ → ProbabilityMeasure (HmsosLocalSobolevField s η))
    (ν : ProbabilityMeasure (HmsosLocalSobolevField s η))
    (hν : Filter.Tendsto νs atTop (𝓝 ν)) :
    Filter.Tendsto (fun n => hmsosPhysicalImageOfLocalFieldLaw A (νs n)) atTop
      (𝓝 (hmsosPhysicalImageOfLocalFieldLaw A ν)) := by
  let G := @hmsosLocalSobolevFieldDistribution s η
  let P := hmsosDistributionPullback A
  have hcomp (μ : ProbabilityMeasure (HmsosLocalSobolevField s η)) :
      hmsosPhysicalImageOfLocalFieldLaw A μ = μ.map (P ∘ G) := by
    apply Subtype.ext
    change ((μ : Measure (HmsosLocalSobolevField s η)).map G).map P =
      (μ : Measure (HmsosLocalSobolevField s η)).map (P ∘ G)
    exact Measure.map_map
      (hmsosDistributionPullback A).continuous.measurable
      (continuous_hmsosLocalSobolevFieldDistribution s η).measurable
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    νs ν hν ((hmsosDistributionPullback A).continuous.comp
      (continuous_hmsosLocalSobolevFieldDistribution s η))
  rw [hcomp ν]
  exact hmap.congr' (Filter.Eventually.of_forall fun n => (hcomp (νs n)).symm)

/-- Every realization of the physical limit law is the pullback image realization, evaluated by
the source's test-side rule. -/
theorem hmsos_physical_reference_limit_realization
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : HmsosDistributionPairings) (f : HmsosZeroMeanSmoothTest) :
    hmsosDistributionPullback A T f =
      T ⟨hmsosPullbackSmoothTest A f.1,
        hmsosPullbackSmoothTest_integral_zero A f⟩ :=
  hmsosDistributionPullback_apply A T f

/-! ### Statement — distributional transfer and continuous mapping

The map is the continuous linear equivalence `hmsosDistributionPullbackEquiv A`; its evaluation
on a realization is `hmsos_physical_reference_limit_realization`, exactly `T(F ∘ A)`. The
probability law of each physical realization is defined as the image measure
`hmsosPhysicalReferenceLimitLaw A ν`. Its weak convergence from a diagonal limit law is
`hmsos_physical_height_pullback_tendsto`, by the continuous mapping theorem.

The GFF test covariance identity is `hmsos_gffCovariance_pullback`: its conclusion is the
source amplitude `σ/|det A|` and coordinates `L∘A⁻¹`. When `A` is the reference matrix, the
previous node `coordinateChangeReferenceMatrix_det` supplies `det A=ρ₃>0`.

This statement covers the smooth-test distributional image. The local rectangle sine coefficient
transport under a general `A` is not identified with a rectangle-indexed `HmsosLocalSobolevField`
by this module; those coefficient spaces are axis-rectangle indexed, while `A` sends a rectangle
to a parallelogram.
-/

end TiltedIsing.Impl.Transfer

end
