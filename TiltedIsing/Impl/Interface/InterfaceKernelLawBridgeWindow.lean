-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeEncoder

/-! # Window observations and the physical encoder

The groups retained by the window observation contain every group read by the
site coordinates in that window (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Restricting complete groups to those visible from the black triangles of
`A` preserves every physical site record in `A`. -/
theorem interfaceKernelLawPhysicalSites_window_eq_encoder {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (A : Finset (ℤ × ℤ)) :
    interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M)
      (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M)
        (interfacePerturbedWindowVisible
          (A.image fun x => quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex x))) X) A =
      fun x => (interfaceJointEncode U β M X).1 x.1 := by
  rw [← interfaceKernelLawPhysicalSites_complete_eq_encoder]
  funext x
  have heq :
      (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M)
        (interfacePerturbedWindowVisible
          (A.image fun x => quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex x))) X).filter
          (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x.1) =
      (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M)
        (fun _ => True) X).filter
          (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x.1) := by
    ext G
    simp only [interfacePerturbedCompleteObservation, Finset.mem_filter, and_true]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      refine ⟨⟨h.1, ?_⟩, h.2⟩
      have hm := h.2
      unfold InterfaceGroupMeets planarPreimage interfaceGroupTriangles at hm
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion] at hm
      obtain ⟨q, hq, htri⟩ := hm
      exact ⟨q, hq, _, htri, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  simp only [interfaceKernelLawPhysicalSites, interfaceSurfaceDatum, heq]

end
end TiltedIsing.Impl.Interface
