-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapVertical
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapReference
public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarVerticalFamily

/-! # Vertical defect under a common reference pattern

The first-exit admissibility test for a rebased vertical defect, with
local agreement derived from its reference footprint (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

/-- A vertical defect rebased over the rebuilt lower history is admissible
when the prescribed common pattern carries the lower and vertical footprints. -/
theorem interfacePlanarSwap_defect_admissible_of_commonFootprints
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (d : ↥H.vertical)
    (hd : H.assignedFootprint (.inr d) ⊆ P) :
    AdmissibleOneStep (planarHistory_rebaseSpin 2 d.1.1.1 H.lower.finalState.1
      (H.lower.rebaseFinal ψ)) := by
  have hf := H.lower.rebaseFinal_constraints ψ P hP hψP
  obtain ⟨h, hh⟩ := interface_exists_sosSpin_of_antitone (H.lower.rebaseFinal ψ)
    (planarHistory_state_ends ⟨H.lower.rebaseFinal ψ, hf.1⟩ 2 (ψ.ends 2)) hf.2.2
  have hloc := interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d (hd.trans hψP)
  rw [hh] at hloc ⊢
  exact interfacePlanarSwapVertical_admissible_of_localAgreement _ _ h
    ((admissibleOneStep_iff_planeNoBubble _).mp d.1.2.2.1).1 hloc

/-- Rebase a vertical defect while retaining its sorting identity and support. -/
noncomputable def interfacePlanarSwap_defect_of_commonFootprints
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (d : ↥H.vertical) (hd : H.assignedFootprint (.inr d) ⊆ P) :
    InterfaceFinitePlanarVerticalDefect (H.lower.rebaseFinal ψ) := by
  have hf := H.lower.rebaseFinal_constraints ψ P hP hψP
  have hloc := interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d (hd.trans hψP)
  have hs : ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1 →
      H.lower.finalState.1 c = H.lower.rebaseFinal ψ c := fun c hc =>
    hloc c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  have hfix : tetris 2 (H.lower.rebaseFinal ψ) = H.lower.rebaseFinal ψ :=
    tetris_eq_self_of_antitone 2 _
      (planarHistory_state_ends ⟨H.lower.rebaseFinal ψ, hf.1⟩ 2 (ψ.ends 2)) hf.2.2
  refine ⟨⟨planarHistory_rebaseSpin 2 d.1.1.1 H.lower.finalState.1
    (H.lower.rebaseFinal ψ), ?_⟩, ?_,
    interfacePlanarSwap_defect_admissible_of_commonFootprints H P hP hψP d hd, ?_, ?_⟩
  · rw [planarHistory_rebaseSpin_changes 2 _ _ _ hs]
    exact d.1.1.2
  · exact planarHistory_rebaseSpin_tetris 2 _ _ _ d.1.2.1 hfix hs
  · rw [planarHistory_rebaseSpin_support 2 _ _ _ hs]
    exact d.1.2.2.2.1
  · rw [planarHistory_rebaseSpin_support 2 _ _ _ hs]
    exact d.1.2.2.2.2

end TiltedIsing.Impl.Interface
