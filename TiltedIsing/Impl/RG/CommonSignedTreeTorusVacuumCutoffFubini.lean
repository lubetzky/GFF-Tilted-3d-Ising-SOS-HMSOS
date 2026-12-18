-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import Mathlib.Tactic

/-! # Finite-window scalar composition at the cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- On a finite window, the corrected incoming interaction is the
connected logarithm after the cutoff correction. Its incremental vacuum
equals the ratio of two original Gaussian vacuum evaluations. The
compensator is inserted between the outer contraction and the cutoff
correction, and the same compensated polynomial occurs in both evaluations.
The covariance matrices can be arbitrary finite restrictions of plane
pairings. §5.4.1 [`sec:infrared-scales`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumCutoffIncrement_eq_windowMoments_of_nonzero {n m : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (correction shell : Matrix (Fin m) (Fin m) ℂ)
    (X : Algebra n) (J : Algebra m) (hX : GrassmannEven X) (hJ : GrassmannEven J) :
    let Y := finiteVolumeShellMoment fast LinearMap.id lift X * J
    let Z := finiteVolumeShellMoment correction LinearMap.id LinearMap.id Y
    let aug := grassmannScalarPart m Z
    let V := finiteVolumeConnectedInteraction (aug⁻¹ • Z)
    aug ≠ 0 →
    IsNilpotent V ∧
      gaussianCovarianceFunctional shell (IsNilpotent.exp V) =
        gaussianCovarianceFunctional (correction + shell) Y /
          gaussianCovarianceFunctional correction Y := by
  intro Y Z aug V haug
  have hY : GrassmannEven Y := (shellMoment_even fast LinearMap.id lift hX).mul hJ
  have hZ : GrassmannEven Z := shellMoment_even correction LinearMap.id LinearMap.id hY
  obtain ⟨hn, hres⟩ := finiteVolumeShellMoment_eq_uvVacuum_smul shell
    LinearMap.id LinearMap.id Z hZ haug
  refine ⟨hn, ?_⟩
  have hz : gaussianCovarianceFunctional correction Y = aug := by
    unfold aug Z
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hv := congrArg (grassmannScalarPart m) hres
  rw [map_smul, smul_eq_mul, ← lastMode_selectedMoment_add_covariance correction shell _ Y] at hv
  simp only [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply] at hv
  rw [hz]
  exact (eq_div_iff haug).mpr ((mul_comm _ _).trans hv.symm)

end TiltedIsing.Impl.RG.Packet3

