-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapFootprint
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceInvariants

/-! # Overlap graph of the planar reference swap

The three-stage base objects and their overlap graph are preserved under
rebasing on a common reference pattern (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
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

/-- Rebase lower components and vertical defects on the same common pattern. -/
def interfacePlanarSwap_baseEquiv :
    H.BaseObject ≃ (interfacePlanarSwap_history H P hP hψP hD).BaseObject :=
  Equiv.sumCongr (H.lower.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv
    (interfacePlanarSwap_verticalEquiv H P hP hψP hD)

/-- Every base object retains its assigned footprint. -/
theorem interfacePlanarSwap_baseEquiv_footprint (a : H.BaseObject) :
    (interfacePlanarSwap_history H P hP hψP hD).assignedFootprint
      (interfacePlanarSwap_baseEquiv H P hP hψP hD a) = H.assignedFootprint a := by
  cases a with
  | inl C =>
    exact H.lower.rebase_componentFootprint ψ P hP hψP C
  | inr d =>
    exact interfacePlanarSwap_verticalEquiv_footprint H P hP hψP hD d

/-- The complete three-stage overlap graph is preserved. -/
def interfacePlanarSwap_graphIso : H.overlapGraph ≃g
    (interfacePlanarSwap_history H P hP hψP hD).overlapGraph where
  toEquiv := interfacePlanarSwap_baseEquiv H P hP hψP hD
  map_rel_iff' := by
    intro a b
    change (interfacePlanarSwap_baseEquiv H P hP hψP hD a ≠
      interfacePlanarSwap_baseEquiv H P hP hψP hD b ∧
      ((interfacePlanarSwap_history H P hP hψP hD).assignedFootprint
        (interfacePlanarSwap_baseEquiv H P hP hψP hD a) ∩
       (interfacePlanarSwap_history H P hP hψP hD).assignedFootprint
        (interfacePlanarSwap_baseEquiv H P hP hψP hD b)).Nonempty) ↔
      (a ≠ b ∧ (H.assignedFootprint a ∩ H.assignedFootprint b).Nonempty)
    rw [(interfacePlanarSwap_baseEquiv H P hP hψP hD).injective.ne_iff,
      interfacePlanarSwap_baseEquiv_footprint, interfacePlanarSwap_baseEquiv_footprint]

/-- Corresponding overlap components have the same complete footprint. -/
theorem interfacePlanarSwap_componentFootprint
    (C : H.overlapGraph.ConnectedComponent) :
    (interfacePlanarSwap_history H P hP hψP hD).componentFootprint
      ((interfacePlanarSwap_graphIso H P hP hψP hD).connectedComponentEquiv C) =
      H.componentFootprint C := by
  let g := interfacePlanarSwap_graphIso H P hP hψP hD
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    let a := g.symm d
    have ha : a ∈ C.supp :=
      SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    have he : interfacePlanarSwap_baseEquiv H P hP hψP hD a = d := g.apply_symm_apply d
    rw [← he, interfacePlanarSwap_baseEquiv_footprint] at hqd
    exact hqd
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    refine Set.mem_iUnion₂.mpr ⟨g d,
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd, ?_⟩
    change q ∈ (interfacePlanarSwap_history H P hP hψP hD).assignedFootprint
      (interfacePlanarSwap_baseEquiv H P hP hψP hD d)
    rwa [interfacePlanarSwap_baseEquiv_footprint]

end
end TiltedIsing.Impl.Interface
