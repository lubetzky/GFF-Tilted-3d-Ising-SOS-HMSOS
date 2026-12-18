-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
public import TiltedIsing.Impl.Transfer.WitnessEndpointActualScalarHistory

/-! # Connected readout of the scalar-free endpoint history -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The next actual scalar-free endpoint is the derivative of the connected
finite-volume shell output in the current scalar-free endpoint direction.
The zero-source shell and its normalization are the ones used by the same
history (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_connectedHistory_hasDerivAt_of_exp {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (j : ℕ) (V : Algebra d)
    (hunit : IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j))))
    (hV : GrassmannEven V) (hV₀ : grassmannScalarPart d V = 0)
    (hZ : finiteVolumeNormalizedPartitionStep (C j) (ξ j) (ψ j) (A j)
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j) = IsNilpotent.exp V)
    (hE : GrassmannEven (witnessEndpointGaussianStep (C j)
      (ExteriorAlgebra.map ((ξ j).prod (ψ j)))
      ((ExteriorAlgebra.map ((ξ j).prod (ψ j)))
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j)))
      (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j))) :
    HasDerivAt (fun t : ℂ => finiteVolumeConnectedInteraction
      (finiteVolumeNormalizedPartitionStep (C j) (ξ j) (ψ j) (A j)
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j + t •
          (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j *
            finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j))))
      (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ (j + 1)) 0 := by
  have h := witnessEndpoint_connectedShell_hasDerivAt_of_exp (C j) (ξ j) (ψ j) (A j)
    (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j)
    (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j) V hunit hV hV₀ hZ hE
  simpa only [witnessEndpointScalarFreeHistory, grassmannScalarPart, Module.Basis.coord_apply] using h

end TiltedIsing.Impl.Transfer
