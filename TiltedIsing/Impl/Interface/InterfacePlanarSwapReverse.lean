-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapChanges
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEquiv

/-! # Reverse domain of the planar reference swap

The common physical pattern contains the footprints of the rebased history,
so it also admits the reverse swap (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)

/-- The lower-stage footprints stay in the common pattern. -/
theorem interfacePlanarSwap_reverse_lower :
    ∀ d, (interfacePlanarSwap_history H P hP hψP hD).lower.assignedFootprint d ⊆ P :=
  H.lower.rebase_footprints_subset ψ P hP hψP

/-- The vertical footprints stay in the common pattern. -/
theorem interfacePlanarSwap_reverse_vertical :
    ∀ d : ↥(interfacePlanarSwap_history H P hP hψP hD).vertical,
      (interfacePlanarSwap_history H P hP hψP hD).assignedFootprint (.inr d) ⊆ P := by
  intro d
  obtain ⟨a, rfl⟩ := (interfacePlanarSwap_verticalEquiv H P hP hψP hD).surjective d
  rw [interfacePlanarSwap_verticalEquiv_footprint]
  exact hD a

/-- Swapping back restores the actual assembled interface spin field. -/
theorem interfacePlanarSwap_reverse_interface
    (hφP : P ⊆ orientedReferenceFaces φ.spin) :
    (interfacePlanarSwap_history (interfacePlanarSwap_history H P hP hψP hD) P
      (interfacePlanarSwap_reverse_lower H P hP hψP hD) hφP
      (interfacePlanarSwap_reverse_vertical H P hP hψP hD)).interface.1 = H.interface.1 := by
  have hl : ((H.lower.rebase ψ P hP hψP).rebase φ P
      (H.lower.rebase_footprints_subset ψ P hP hψP) hφP).finalState.1 =
      H.lower.finalState.1 :=
    congrArg (fun x : SosFinitePlanarHistory φ => x.finalState.1)
      (H.lower.rebase_roundtrip ψ P hP hψP hφP)
  change planarHistory_rebaseSpin 2
    (planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1 (H.lower.rebaseFinal ψ))
    (H.lower.rebaseFinal ψ) ((H.lower.rebase ψ P hP hψP).rebaseFinal φ) = H.interface.1
  change (H.lower.rebase ψ P hP hψP).rebaseFinal φ = H.lower.finalState.1 at hl
  rw [hl]
  apply planarHistory_rebaseSpin_roundtrip
  intro c hc
  exact interfacePlanarSwap_interface_localAgreement H P hψP hD c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

end
end TiltedIsing.Impl.Interface
