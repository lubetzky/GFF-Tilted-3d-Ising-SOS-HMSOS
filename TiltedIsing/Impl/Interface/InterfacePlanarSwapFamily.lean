-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapInvariants

/-! # Vertical family under a common-pattern reference swap

The rebased unordered family preserves the individual supports and their
separation (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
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

/-- The unordered family of rebased vertical defects. -/
def interfacePlanarSwap_family : Finset (InterfaceFinitePlanarVerticalDefect (H.lower.rebaseFinal ψ)) :=
  Finset.univ.image (fun d : ↥H.vertical =>
    interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d))

/-- The rebased family has the same separation of transverse supports. -/
theorem interfacePlanarSwap_family_separated :
    ∀ d ∈ interfacePlanarSwap_family H P hP hψP hD,
    ∀ e ∈ interfacePlanarSwap_family H P hP hψP hD, d ≠ e →
    ∀ x ∈ axisDefectSupport 2 d.1.1 (H.lower.rebaseFinal ψ),
    ∀ y ∈ axisDefectSupport 2 e.1.1 (H.lower.rebaseFinal ψ), ¬ (x = y ∨ SqStarAdj x y) := by
  intro d hd e he hne x hx y hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
  rw [interfacePlanarSwap_defect_support] at hx hy
  apply H.separated a.1 a.2 b.1 b.2 ?_ x hx y hy
  intro hab
  apply hne
  have : a = b := Subtype.ext hab
  subst b
  rfl

/-- Every changed column of the assembled interface belongs to a family member. -/
theorem interfacePlanarSwap_interface_support_cover :
    ∀ x ∈ axisDefectSupport 2 H.interface.1 H.lower.finalState.1,
      ∃ d : ↥H.vertical, x ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1 := by
  intro x hx
  rw [axisDefectSupport_eq_changedCube_image] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  by_contra hn
  push Not at hn
  apply hc
  exact H.patch.2 c (fun d hd => hn ⟨d, hd⟩)

include hψP hD in
/-- The old and rebuilt lower states agree near the entire assembled support. -/
theorem interfacePlanarSwap_interface_localAgreement :
    ∀ c, axisPlanePoint 2 c ∈ nbhd2 (axisDefectSupport 2 H.interface.1 H.lower.finalState.1) →
      H.lower.finalState.1 c = H.lower.rebaseFinal ψ c := by
  intro c hc
  obtain ⟨x, hx, hdist⟩ := mem_nbhd2_exists hc
  obtain ⟨d, hd⟩ := interfacePlanarSwap_interface_support_cover H x hx
  exact interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d ((hD d).trans hψP) c
    (mem_nbhd2_of_sqStarDist_le hd hdist)

include hP hψP hD in
/-- The rebase of the assembled interface remains admissible. -/
theorem interfacePlanarSwap_interface_admissible :
    AdmissibleOneStep (planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1
      (H.lower.rebaseFinal ψ)) := by
  have hf := H.lower.rebaseFinal_constraints ψ P hP hψP
  obtain ⟨h, hh⟩ := interface_exists_sosSpin_of_antitone (H.lower.rebaseFinal ψ)
    (planarHistory_state_ends ⟨H.lower.rebaseFinal ψ, hf.1⟩ 2 (ψ.ends 2)) hf.2.2
  have hloc := interfacePlanarSwap_interface_localAgreement H P hψP hD
  rw [hh] at hloc ⊢
  exact interfacePlanarSwapVertical_admissible_of_localAgreement _ _ h
    ((admissibleOneStep_iff_planeNoBubble _).mp H.admissible).1 hloc

include hψP hD in
/-- The assembled vertical excess is invariant under the reference swap. -/
theorem interfacePlanarSwap_interface_excess :
    (∑' b : Bond, sosLocalityBondWeight
      (planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1 (H.lower.rebaseFinal ψ))
      (H.lower.rebaseFinal ψ) b) =
    ∑' b : Bond, sosLocalityBondWeight H.interface.1 H.lower.finalState.1 b :=
  interfacePlanarSwapVertical_excess_of_localAgreement _ _ _
    (interfacePlanarSwap_interface_localAgreement H P hψP hD)

end
end TiltedIsing.Impl.Interface
