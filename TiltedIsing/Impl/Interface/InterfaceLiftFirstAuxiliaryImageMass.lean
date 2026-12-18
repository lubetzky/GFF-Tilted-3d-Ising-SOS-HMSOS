-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRegrouping
public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPhysicalCompletion

/-! # The lift-first primitive on a prescribed sector (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]) -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- The full-reference lift-first primitive sum equals the rooted physical image mass. -/
theorem interfaceLiftFirstPrimitiveIn_reference_eq_imageMass {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n a b) :
    let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.val)
    let S := U.sectorEquiv s
    interfaceLiftFirstPrimitiveIn U s t
        (cylFaces (auxiliaryPeriodMap S) (auxiliaryReference S)) =
      interfaceImageMass U t hn M := by
  intro s S
  rw [interfaceLiftFirstPrimitiveIn_reference_eq]
  exact interfaceAuxiliaryPrimitive_eq_imageMass U t hn M

end TiltedIsing.Impl.Interface

/-!
## Prescribed-sector identification, Proposition 4.15 [`prop:interface-perturbed-positive-completion`]

* The matching on the prescribed sector is M : RootingVolumeTorusTiling n a b.
  The size condition hn selects the same finite diagonal torus as the physical image law.
* The perturbation and inverse temperature are U and t.
* The left side is the positive primitive sum on the matching's cylinder with the
  whole reference orbit window. The nonempty cases and the inactive convention enter
  through interfaceLiftFirstPrimitiveIn.
* The right side is interfaceImageMass at exactly U, t and M.
-/
