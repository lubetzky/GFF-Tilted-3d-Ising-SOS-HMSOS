-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRestartable
import TiltedIsing.Impl.RG.CommonSignedTreeTorusDefectResummation

/-! # The normalized moment of a convergent prepared shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The positive-degree sum for a prepared step is the interaction obtained
by normalizing its actual outgoing moment. The nonzero scalar is exported
on the same moment. -/
theorem physicalT3PreparedStep_connected_eq_of_connectedSum
    (k : ℕ) (P W : Algebra G.modes) (hP : IsNilpotent P) (hW : IsNilpotent W)
    (z : ℂ) :
    let C := physicalT3HybridCovariance G A u k
    let ψ := G.projection (physicalNativeShellChart A) (k + 1)
    let L := finiteVolumeBBFGridLogCoefficient C ψ P
    let M := physicalT3PreparedStep G A u k P
    Summable (fun r => ‖L r‖) → HasSum L (z • 1 + W) →
      grassmannScalarPart G.modes M = Complex.exp z ∧
      grassmannScalarPart G.modes M ≠ 0 ∧
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes M)⁻¹ • M) = W := by
  intro C ψ L M hL hSum
  have hZero : grassmannScalarPart G.modes W = 0 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact (hW.map (ExteriorAlgebra.algebraMapInv : Algebra G.modes →ₐ[ℂ] ℂ)).eq_zero
  have hScalarSum : grassmannScalarPart G.modes (z • 1 + W) = z := by
    rw [map_add, map_smul, hZero, add_zero, grassmannScalarPart_eq_augmentation,
      AlgHom.toLinearMap_apply, map_one, smul_eq_mul, mul_one]
  have h := finiteOutput_eq_shellLogSeries_of_summable C ψ P hP hL
  dsimp only at h
  rw [hSum.tsum_eq, hScalarSum, add_sub_cancel_left] at h
  have hOutput := h hW
  have hScalar : grassmannScalarPart G.modes M = Complex.exp z := congrArg Prod.snd hOutput
  exact ⟨hScalar, hScalar.symm ▸ Complex.exp_ne_zero z, congrArg Prod.fst hOutput⟩

end TiltedIsing.Impl.RG.Packet3
