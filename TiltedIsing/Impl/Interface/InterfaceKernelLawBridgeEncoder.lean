-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePhysicalSites
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoder

/-! # Physical site observations and the joint encoder

The restricted kernel records complete groups meeting the observation window
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); the joint encoder reads their site-relative data
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The site observation of the complete physical groups is exactly the
surface coordinate of the joint encoder restricted to the same sites. -/
theorem interfaceKernelLawPhysicalSites_complete_eq_encoder {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (A : Finset (ℤ × ℤ)) :
    interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M)
      (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M)
        (fun _ => True) X) A =
      fun x => (interfaceJointEncode U β M X).1 x.1 := by
  rfl

end
end TiltedIsing.Impl.Interface
