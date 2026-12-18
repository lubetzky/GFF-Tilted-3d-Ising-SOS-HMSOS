-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldAbsorptionLimit
public import TiltedIsing.Impl.RG.CoefficientRgSampledPhysicalIntegration
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSitePullback
import TiltedIsing.Impl.RG.ReferenceUVExternalGaussianFubini
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # Pull the compensated finite field moment back to the original sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Transfer
open scoped Topology

private theorem field_shellMoment_map_surviving {n d e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (R : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (X : Algebra n) :
    finiteVolumeShellMoment C LinearMap.id (P.comp R) X =
      ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id R X) := by
  let F := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod R
  let E := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap P
  have he : E.comp F =
      (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod (P.comp R) := rfl
  change referenceUV_gaussianWithSurvivors C (ExteriorAlgebra.map (E.comp F) X) = _
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact referenceUV_gaussianWithSurvivors_map C P _

/-- Compose the three finite Gaussian stages on their original
polynomial. The correction and native integration use one compensated
covariance. Projection and the complete absorbed wave are composed
with the original slow lift in the surviving factors. -/
theorem vacuumPlanarSpatial_compensatedFieldMoment_eq_pulledBack
    {n m d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C H J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (X : Algebra n)
    (hA : (1 + J.transpose * (C+H)).det ≠ 0) :
    let L := firstStepGaussianLinearGeneratorMap b w
    let A := 1 + J.transpose * (C+H)
    let B := 1 + (C+H) * J.transpose
    let K := (C+H) * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let Q := J - J * K.transpose * J
    let site := fast + Matrix.of (fun u v => ∑ i, ∑ j, b u i * K i j * w v j)
    finiteVolumeShellMoment H LinearMap.id emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (finiteVolumeShellMoment fast LinearMap.id L X * bilinearExp m J)) =
      A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
        finiteVolumeShellMoment site LinearMap.id ((emit.comp R).comp L) X) := by
  intro L A B K R Q site
  let X₀ := finiteVolumeShellMoment fast LinearMap.id L X
  rw [← lastMode_selectedMoment_add_covariance]
  have hmap := field_shellMoment_map_surviving (C+H) LinearMap.id emit (X₀ * bilinearExp m J)
  rw [LinearMap.comp_id] at hmap
  rw [hmap]
  change ExteriorAlgebra.map emit
      (finiteVolumeShellMoment (C+H) LinearMap.id LinearMap.id (X₀ * bilinearExp m J)) = _
  rw [vacuumPlanarSpatial_absorbField_of_denominator (C+H) J X₀ hA,map_smul,map_mul]
  change A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
    ExteriorAlgebra.map emit (finiteVolumeShellMoment K LinearMap.id R X₀)) = _
  rw [← field_shellMoment_map_surviving]
  have hp := physicalTorusLiftedSiteMoment_eq_add_covariance fast K L
    LinearMap.id (emit.comp R) b w (LinearMap.id_comp L) X
  simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply, LinearMap.id_comp] using
    congrArg (fun Y => A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) * Y)) hp

/-- Multiplying the finite moment by a nonzero scalar and a fixed
even nilpotent exponential adds its exponent to the normalized
connected interaction. -/
theorem vacuumPlanarSpatial_connectedInteraction_scaled_residual
    {n : ℕ} (J Z : Algebra n) (d : ℂ) (hd : d ≠ 0)
    (hJ : IsNilpotent J) (hJe : GrassmannEven J) (hEven : GrassmannEven Z)
    (hZ : grassmannScalarPart n Z ≠ 0) :
    let ψ := grassmannScalarPart n
    let M := d • (IsNilpotent.exp J * Z)
    finiteVolumeConnectedInteraction ((ψ M)⁻¹ • M) =
      J + finiteVolumeConnectedInteraction ((ψ Z)⁻¹ • Z) := by
  intro ψ M
  let U := (ψ Z)⁻¹ • Z
  have hU : ψ U = 1 := by
    rw [show U = (ψ Z)⁻¹ • Z from rfl,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hZ
  let e : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have heq : ψ = e.toLinearMap := grassmannScalarPart_eq_augmentation _
  have hε : e (IsNilpotent.exp J) = 1 := by
    rw [IsNilpotent.map_exp hJ e,isNilpotent_iff_eq_zero.mp (hJ.map e),IsNilpotent.exp_zero]
  have hψ : ψ M = d * ψ Z := by
    rw [heq]
    change e (d • (IsNilpotent.exp J * Z)) = d * e Z
    rw [map_smul,map_mul,hε,one_mul,smul_eq_mul]
  have hnrm : (ψ M)⁻¹ • M = IsNilpotent.exp J * U := by
    rw [hψ]
    simp only [M,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hd,mul_one,U,mul_smul_comm]
  have hn := finiteVolume_exp_connectedInteraction U (hEven.smul _) hU
  have hc := hJe.commute (finiteVolumeConnectedInteraction U)
  calc
    _ = finiteVolumeConnectedInteraction (IsNilpotent.exp J * U) := congrArg _ hnrm
    _ = finiteVolumeConnectedInteraction (IsNilpotent.exp (J + finiteVolumeConnectedInteraction U)) := by
      conv_lhs => rw [← hn.2, ← IsNilpotent.exp_add_of_commute hc hJ hn.1]
    _ = _ := finiteVolumeConnectedInteraction_nilpotentExp _ (hc.isNilpotent_add hJ hn.1)

/-- The projected residual exponential and the determinant drop out of
the two identical source directions on the normalized field germ. -/
theorem vacuumPlanarSpatial_repeatedFieldReadout_scaled_residual
    {n : ℕ} {E : Finset CoefficientRgEdge} (Z : CoefficientRgFiniteSource E → Algebra n)
    (J : Algebra n) (d : ℂ) (hd : d ≠ 0) (hJ : IsNilpotent J) (hJe : GrassmannEven J)
    (hZ : ∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧ grassmannScalarPart n (Z X) ≠ 0)
    (e : E) (I : Finset (Fin (2*n))) :
    let M X := d • (IsNilpotent.exp J * Z X)
    let read (Y : CoefficientRgFiniteSource E → Algebra n) X :=
      (monomialBasis n).coord I
        (finiteVolumeConnectedInteraction ((grassmannScalarPart n (Y X))⁻¹ • Y X))
    let word : Fin 2 → E := fun _ => e
    coefficientRgSourceTaylorReadout (read M) word = coefficientRgSourceTaylorReadout (read Z) word := by
  intro M read word
  have h : read M =ᶠ[𝓝 0] fun X => (monomialBasis n).coord I J + read Z X := by
    filter_upwards [hZ] with X hX
    exact (congrArg ((monomialBasis n).coord I)
      (vacuumPlanarSpatial_connectedInteraction_scaled_residual J (Z X) d hd hJ hJe hX.1 hX.2)).trans
        (map_add _ _ _)
  unfold coefficientRgSourceTaylorReadout
  rw [(h.iteratedFDeriv ℂ 2).eq_of_nhds]
  simp only [iteratedFDeriv_succ_eq_comp_right,fderiv_const_add]

end TiltedIsing.Impl.RG.Packet3

