-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData

/-! # Physical site observations for the kernel-law bridge

The complete groups meeting the observation set are recorded at each site
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The record is the same one used by the
finite-volume encoder, including its exceptional nonplanar value.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The site-indexed observation of actual geometric groups, using the
physical encoder's site-relative records. -/
def interfaceKernelLawPhysicalSites {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (groups : Finset (InterfaceGroupOf M)) (A : Finset (ℤ × ℤ)) :
    A → InterfaceJointLimitSurface :=
  fun x => interfaceSurfaceDatum enl groups x.1

/-- A physical site observation is planar exactly when each group meeting
that site has finite planar lift. -/
theorem interfaceKernelLawPhysicalSites_isSome_iff
    {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (groups : Finset (InterfaceGroupOf M)) (A : Finset (ℤ × ℤ)) (x : A) :
    (interfaceKernelLawPhysicalSites enl groups A x).isSome ↔
      ∀ G ∈ groups.filter (fun G => InterfaceGroupMeets enl G x.1),
        PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x.1 := by
  simp [interfaceKernelLawPhysicalSites, interfaceSurfaceDatum]

end
end TiltedIsing.Impl.Interface
