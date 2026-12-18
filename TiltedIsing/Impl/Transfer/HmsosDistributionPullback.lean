-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferFields

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Physical pullback on field pairings

This module constructs `T ↦ (F ↦ T(F ∘ A))` as a continuous linear map on pairing
functionals of integral-zero smooth tests, the test realization of
distributions modulo constants. In the paper's convention this map is not `T ↦ T ∘ A`:
by change of variables `⟨Y, F ∘ A⟩ = |det A|⁻¹⟨Y ∘ A⁻¹, F⟩`, so for the matrix `A` of
eq. (6.1) [`eq:physical-coordinate-matrix`], where `det A = ρ₃`, the image of `Y` is `ρ₃⁻¹ Y ∘ A⁻¹`,
as in the proof of Proposition 6.6 [`prop:physical-height-transfer`]. The source's Jacobian identity guarantees
that `F ∘ A` remains integral zero. The continuous linear equivalence below
is the pairing-level map used in the transfer argument. Extending it to
`HmsosLocalSobolevField` also requires transporting the rectangle spectral
coordinates compatibly.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Topology
open scoped ContDiff

/-- A smooth compactly supported test pulled back along a linear
equivalence. This realizes the test-side map `F ↦ F ∘ A` of
Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def hmsosPullbackSmoothTest
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : HmsosSmoothTest) : HmsosSmoothTest := by
  let Ac : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toContinuousLinearEquiv
  refine ⟨fun x => f.1 (Ac x), ?_, ?_⟩
  · exact ContDiff.comp_continuousLinearMap (f := f.1)
      (g := Ac.toContinuousLinearMap) f.2.1
  · exact f.2.2.comp_homeomorph Ac.toHomeomorph

/-- Smooth compactly supported tests of integral zero. -/
abbrev HmsosZeroMeanSmoothTest :=
  {f : HmsosSmoothTest // ∫ u, f.1 u = 0}

/-- Test-pairing functionals on integral-zero tests, representing
distributions modulo constants. -/
abbrev HmsosDistributionPairings := HmsosZeroMeanSmoothTest → ℝ

/-- A linear coordinate equivalence rescales Lebesgue measure by a constant
Jacobian, so it preserves the integral-zero test space. -/
theorem hmsosPullbackSmoothTest_integral_zero
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : HmsosZeroMeanSmoothTest) :
    ∫ x, (hmsosPullbackSmoothTest A f.1).1 x = 0 := by
  let Ac : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toContinuousLinearEquiv
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    Ac.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det A)
  have hmap : Measure.map e volume =
      ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)))⁻¹| • volume := by
    simpa [e, Ac] using
      (MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) hdet)
  calc
    ∫ x, (hmsosPullbackSmoothTest A f.1).1 x = ∫ x, f.1.1 (e x) := rfl
    _ = ∫ y, f.1.1 y ∂Measure.map e volume :=
      (MeasureTheory.integral_map_equiv e f.1.1).symm
    _ = ∫ y, f.1.1 y ∂(ENNReal.ofReal |(LinearMap.det
          (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))⁻¹| • volume) := by
      rw [hmap]
    _ = 0 := by rw [integral_smul_measure, f.2]; simp

/-- Pullback of a field pairing functional by `A`, defined by precomposition
on tests. Its evaluation is exactly `T(F ∘ A)`. -/
noncomputable def hmsosDistributionPullback
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    HmsosDistributionPairings →L[ℝ] HmsosDistributionPairings := by
  let ℓ : HmsosDistributionPairings →ₗ[ℝ] HmsosDistributionPairings := {
    toFun := fun T f => T ⟨hmsosPullbackSmoothTest A f.1,
      hmsosPullbackSmoothTest_integral_zero A f⟩
    map_add' := by
      intro T S
      funext f
      rfl
    map_smul' := by
      intro c T
      funext f
      rfl }
  refine ⟨ℓ, ?_⟩
  apply continuous_pi
  intro f
  let fA : HmsosZeroMeanSmoothTest :=
    ⟨hmsosPullbackSmoothTest A f.1,
      hmsosPullbackSmoothTest_integral_zero A f⟩
  exact continuous_apply fA

/-- The pullback acts on each smooth test by precomposition with `A`. -/
theorem hmsosDistributionPullback_apply
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : HmsosDistributionPairings) (f : HmsosZeroMeanSmoothTest) :
    hmsosDistributionPullback A T f =
      T ⟨hmsosPullbackSmoothTest A f.1,
        hmsosPullbackSmoothTest_integral_zero A f⟩ := by
  change T ⟨hmsosPullbackSmoothTest A f.1,
    hmsosPullbackSmoothTest_integral_zero A f⟩ = _
  rfl

/-- The invertible coordinate change induces an invertible continuous
linear map on distributions modulo constants. -/
noncomputable def hmsosDistributionPullbackEquiv
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    HmsosDistributionPairings ≃L[ℝ] HmsosDistributionPairings where
  toLinearEquiv := {
    toFun := hmsosDistributionPullback A
    invFun := hmsosDistributionPullback A.symm
    left_inv := by
      intro T
      funext f
      rw [hmsosDistributionPullback_apply, hmsosDistributionPullback_apply]
      apply congrArg T
      apply Subtype.ext
      apply Subtype.ext
      funext x
      simp [hmsosPullbackSmoothTest]
    right_inv := by
      intro T
      funext f
      rw [hmsosDistributionPullback_apply, hmsosDistributionPullback_apply]
      apply congrArg T
      apply Subtype.ext
      apply Subtype.ext
      funext x
      simp [hmsosPullbackSmoothTest]
    map_add' := (hmsosDistributionPullback A).map_add
    map_smul' := (hmsosDistributionPullback A).map_smul }
  continuous_toFun := (hmsosDistributionPullback A).continuous
  continuous_invFun := (hmsosDistributionPullback A.symm).continuous

/-! ### HELPER Statement — continuous pullback on distributions modulo constants

The map is defined on integral-zero smooth-test pairings, so additive constants are already
quotiented out at the test level. `hmsosPullbackSmoothTest_integral_zero` uses the linear-change
formula for Lebesgue measure, and `hmsosDistributionPullbackEquiv` proves that an invertible
coordinate change gives a continuous linear equivalence with inverse induced by `A.symm`.
Its evaluation formula is `hmsosDistributionPullback_apply`.

The source determinant identity `det A=ρ₃>0` is `coordinateChangeReferenceMatrix_det` in
`QuantitativeCoordinateChangeReferenceCoordinate.lean`. The source's amplitude `σd/ρ₃` and
covariance transformation still need to be combined with this pairing map in the full transfer
corollary.
-/

end TiltedIsing.Impl.Transfer

end
