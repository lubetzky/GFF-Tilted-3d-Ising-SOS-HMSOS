-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapExcess

/-! # Footprints under the planar reference swap

The vertical members retain their assigned physical reference footprints
under a common-pattern swap (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The assigned footprint of each vertical member is preserved by rebasing. -/
theorem interfacePlanarSwap_vertical_assignedFootprint
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (d : ↥H.vertical) :
    (interfacePlanarSwap_history H P hP hψP hD).assignedFootprint
      (.inr ⟨interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d),
        Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩) =
      H.assignedFootprint (.inr d) := by
  change axisReferenceFootprint 2 ψ.spin (nbhd2 (axisDefectSupport 2
    (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d)).1.1
    (H.lower.rebaseFinal ψ))) = _
  rw [interfacePlanarSwap_defect_support]
  exact (planarHistory_footprint_eq_of_localAgreement 2 φ.spin ψ.spin _
    (planarHistory_referenceEq_of_commonFootprint 2 φ.spin ψ.spin
      (planarHistory_reference_orders φ).2.2 (planarHistory_reference_orders ψ).2.2
      (φ.ends 2) (ψ.ends 2) _ ((hD d).trans hψP))).symm

/-- The swap gives a bijection of the two unordered vertical families. -/
def interfacePlanarSwap_verticalEquiv
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P) :
    ↥H.vertical ≃ ↥(interfacePlanarSwap_history H P hP hψP hD).vertical :=
  Equiv.ofBijective
    (fun d => ⟨interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d),
      Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b h => interfacePlanarSwap_defect_injective H P hP hψP hD (congrArg Subtype.val h),
      fun y => by
        obtain ⟨d, _, hd⟩ := Finset.mem_image.mp y.property
        exact ⟨d, Subtype.ext hd⟩⟩

/-- The vertical-family bijection preserves assigned footprints. -/
theorem interfacePlanarSwap_verticalEquiv_footprint
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (d : ↥H.vertical) :
    (interfacePlanarSwap_history H P hP hψP hD).assignedFootprint
      (.inr (interfacePlanarSwap_verticalEquiv H P hP hψP hD d)) =
      H.assignedFootprint (.inr d) :=
  interfacePlanarSwap_vertical_assignedFootprint H P hP hψP hD d

end
end TiltedIsing.Impl.Interface
