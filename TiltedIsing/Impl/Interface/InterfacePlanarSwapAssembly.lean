-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapFamily

/-! # Assembly properties of the vertical reference swap

The rebased interface retains its finite change, sorting, and patch properties
under the common-pattern hypotheses (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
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

include hψP hD in
/-- The assembled rebase is a finite perturbation of its new lower state. -/
theorem interfacePlanarSwap_interface_finite :
    {c | planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1
      (H.lower.rebaseFinal ψ) c ≠ H.lower.rebaseFinal ψ c}.Finite := by
  rw [planarHistory_rebaseSpin_changes 2 _ _ _ (fun c hc =>
    interfacePlanarSwap_interface_localAgreement H P hψP hD c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))]
  exact H.interface.2

include hP hψP hD in
/-- Sorting the assembled rebase recovers the new lower state. -/
theorem interfacePlanarSwap_interface_sorted :
    tetris 2 (planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1
      (H.lower.rebaseFinal ψ)) = H.lower.rebaseFinal ψ := by
  have hf := H.lower.rebaseFinal_constraints ψ P hP hψP
  have hfix : tetris 2 (H.lower.rebaseFinal ψ) = H.lower.rebaseFinal ψ :=
    tetris_eq_self_of_antitone 2 _
      (planarHistory_state_ends ⟨H.lower.rebaseFinal ψ, hf.1⟩ 2 (ψ.ends 2)) hf.2.2
  exact planarHistory_rebaseSpin_tetris 2 _ _ _ H.sorted hfix (fun c hc =>
    interfacePlanarSwap_interface_localAgreement H P hψP hD c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))

/-- The rebased interface agrees with each rebased defect on that defect's support. -/
theorem interfacePlanarSwap_interface_patch_member
    (d : ↥H.vertical) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ axisDefectSupport 2
      (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d)).1.1
      (H.lower.rebaseFinal ψ)) :
    planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1
      (H.lower.rebaseFinal ψ) c =
      (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d)).1.1 c := by
  rw [interfacePlanarSwap_defect_support] at hc
  have hi : axisPlanePoint 2 c ∈ axisDefectSupport 2 H.interface.1 H.lower.finalState.1 := by
    by_contra hn
    have he := planarHistory_eq_off_support 2 H.interface.1 H.lower.finalState.1 c hn
    have hp := H.patch.1 d.1 d.2 c hc
    have hd := interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d
      ((hD d).trans hψP) c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
    have hne : d.1.1.1 c = H.lower.finalState.1 c := hp ▸ he
    -- A supported column can contain unchanged cubes, so membership alone does
    -- not imply that this cube changes. The family patch is proved fiberwise below.
    clear hd hne
    rw [axisDefectSupport_eq_changedCube_image] at hc
    obtain ⟨c', hc', heq⟩ := hc
    have hp' := H.patch.1 d.1 d.2 c' (by
      rw [axisDefectSupport_eq_changedCube_image]
      exact ⟨c', hc', rfl⟩)
    have hn' : axisPlanePoint 2 c' ∉ axisDefectSupport 2 H.interface.1 H.lower.finalState.1 := by
      simpa [heq] using hn
    exact hc' (hp'.symm.trans (planarHistory_eq_off_support 2 _ _ c' hn'))
  simp only [interfacePlanarSwap_defect_of_commonFootprints, planarHistory_rebaseSpin, hi, hc,
    ite_true]
  exact H.patch.1 d.1 d.2 c hc

/-- Outside all rebased family supports, the rebuilt interface is the new lower state. -/
theorem interfacePlanarSwap_interface_patch_outside
    (c : Cube) (hc : ∀ d ∈ interfacePlanarSwap_family H P hP hψP hD,
      axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 (H.lower.rebaseFinal ψ)) :
    planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1
      (H.lower.rebaseFinal ψ) c = H.lower.rebaseFinal ψ c := by
  have hn : axisPlanePoint 2 c ∉ axisDefectSupport 2 H.interface.1 H.lower.finalState.1 := by
    intro hi
    obtain ⟨d, hd⟩ := interfacePlanarSwap_interface_support_cover H _ hi
    apply hc (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d))
      (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
    rwa [interfacePlanarSwap_defect_support]
  simp [planarHistory_rebaseSpin, hn]

/-- The three-stage history rebuilt over the new planar reference. -/
def interfacePlanarSwap_history : InterfaceFinitePlanarHistory ψ where
  lower := H.lower.rebase ψ P hP hψP
  vertical := interfacePlanarSwap_family H P hP hψP hD
  separated := interfacePlanarSwap_family_separated H P hP hψP hD
  interface := ⟨planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1
    (H.lower.rebaseFinal ψ), interfacePlanarSwap_interface_finite H P hψP hD⟩
  admissible := interfacePlanarSwap_interface_admissible H P hP hψP hD
  patch := ⟨by
    intro d hd c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
    exact interfacePlanarSwap_interface_patch_member H P hP hψP hD a c hc,
    interfacePlanarSwap_interface_patch_outside H P hP hψP hD⟩
  sorted := interfacePlanarSwap_interface_sorted H P hP hψP hD

end
end TiltedIsing.Impl.Interface
