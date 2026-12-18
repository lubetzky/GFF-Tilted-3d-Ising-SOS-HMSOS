-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalShift
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarSlotCarrier
import TiltedIsing.Impl.Interface.InterfacePlanarReanchorEquiv
import TiltedIsing.Impl.Sos.PlanarHistoryShiftSlices

/-! # The diagonal lift action on normalized planar blocks and their slots -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem planarPatternHistory_all {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) :
    (∀ d, H.lower.assignedFootprint d ⊆ orientedReferenceFaces φ.spin) ∧
      (∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ orientedReferenceFaces φ.spin) :=
  ⟨H.lower.assignedFootprint_subset, fun _ _ h => h.1⟩

private theorem referenceFaces_shift (φ : PlanarFootprintReference) (v : Cube) :
    orientedReferenceFaces (planarHistory_referenceShift v φ).spin =
      sosLocalityFaceShift v ⁻¹' orientedReferenceFaces φ.spin := by
  ext q
  simp only [orientedReferenceFaces, Set.mem_preimage, Set.mem_ofPred_eq, IsReferencePlaquette,
    planarHistory_referenceShift, sosLocalitySpinShift, sosLocalityFaceShift, Equiv.coe_fn_mk]
  rw [add_right_comm q.1.1]

private def planarHistory_equiv_shift (φ : PlanarFootprintReference) (v : Cube) :
    InterfaceFinitePlanarHistory φ ≃ InterfaceFinitePlanarHistory (planarHistory_referenceShift v φ) := by
  let P := orientedReferenceFaces φ.spin
  have h (H : InterfaceFinitePlanarHistory (planarHistory_referenceShift v φ)) :
      (∀ d, H.lower.assignedFootprint d ⊆ sosLocalityFaceShift v ⁻¹' P) ∧
        (∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ sosLocalityFaceShift v ⁻¹' P) := by
    rw [← referenceFaces_shift φ v]
    exact planarPatternHistory_all H
  exact (Equiv.subtypeUnivEquiv planarPatternHistory_all).symm.trans
    ((interfacePlanarPatternHistory_shiftEquiv P v).trans (Equiv.subtypeUnivEquiv h))

private theorem planarHistory_equiv_shift_apply (φ : PlanarFootprintReference) (v : Cube)
    (H : InterfaceFinitePlanarHistory φ) :
    planarHistory_equiv_shift φ v H = H.shift v := by
  change (interfacePlanarPatternHistory_shiftEquiv (orientedReferenceFaces φ.spin) v
    ⟨H, planarPatternHistory_all H⟩).val = H.shift v
  rw [interfacePlanarPatternHistory_shiftEquiv_apply]
  rfl

/-- Diagonal reanchoring is a bijection on the actual planar normalized
blocks of a tile window. The complete interface changes by the same
translation while the energy and the exact projected mask are fixed. -/
theorem auxiliaryLiftFirst_planarWindowBlock_equiv_diagonalShift
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex)) (k : ℤ) :
    let v : Cube := (k, k, k)
    let ψ := planarHistory_referenceShift v φ
    ∃ e : AuxiliaryLiftFirstPlanarWindowBlock φ T ≃ AuxiliaryLiftFirstPlanarWindowBlock ψ T,
      ∀ B, (e B).val.val = B.val.val.shift v ∧
        (e B).val.val.excess = B.val.val.excess ∧
        auxiliaryLiftFirstPlanarBlockFootprint ψ T (e B) = auxiliaryLiftFirstPlanarBlockFootprint φ T B := by
  intro v ψ
  let Sat (ζ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory ζ) : Prop :=
    (auxiliaryLiftFirstPlanarExpandedGraph H).Connected ∧
      ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
        (triangleSupport T : Set HexVertex)
  let block (ζ : PlanarFootprintReference) :
      AuxiliaryLiftFirstPlanarWindowBlock ζ T ≃ {H : InterfaceFinitePlanarHistory ζ // Sat ζ H} :=
    { toFun := fun B => ⟨B.val.val, B.val.property, B.property⟩
      invFun := fun H => ⟨⟨H.val, H.property.1⟩, H.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs (H : InterfaceFinitePlanarHistory φ) : Sat φ H ↔ Sat ψ (H.shift v) := by
    obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarExpandedGraph_diagonalShift H k
    refine and_congr E.connected_iff ?_
    constructor
    · intro h C
      obtain ⟨D, rfl⟩ := E.surjective C
      rw [hE, auxiliaryLiftFirst_planarTriangleSupport_diagonalShift]
      exact h D
    · intro h C
      have hc := h (E C)
      rw [hE, auxiliaryLiftFirst_planarTriangleSupport_diagonalShift] at hc
      exact hc
  let E : {H : InterfaceFinitePlanarHistory φ // Sat φ H} ≃
      {H : InterfaceFinitePlanarHistory ψ // Sat ψ H} :=
    (planarHistory_equiv_shift φ v).subtypeEquiv (fun H => by
      rw [planarHistory_equiv_shift_apply]
      exact hs H)
  let e := (block φ).trans (E.trans (block ψ).symm)
  refine ⟨e, fun B => ?_⟩
  let H := B.val.val
  have hshift : (e B).val.val = H.shift v := planarHistory_equiv_shift_apply φ v H
  refine ⟨hshift, (congrArg InterfaceFinitePlanarHistory.excess hshift).trans (H.shift_excess v), ?_⟩
  obtain ⟨I, hI⟩ := auxiliaryLiftFirst_planarExpandedGraph_diagonalShift H k
  have edge (q : OrientedReferenceFace) :
      plaquetteEdge (sosLocalityFaceShift v q).1.1 (sosLocalityFaceShift v q).1.2 =
        plaquetteEdge q.1.1 q.1.2 := by
    change plaquetteEdge (q.1.1 + (k, k, k)) q.1.2 = _
    rw [plaquetteEdge_translate]
    simp [diagProj, translateHex, ← Prod.zero_eq_mk]
  ext u
  simp only [auxiliaryLiftFirstPlanarBlockFootprint, Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [hshift]
  constructor
  · rintro ⟨C, q, hq, he⟩
    change q ∈ auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) C at hq
    obtain ⟨D, rfl⟩ := I.surjective C
    rw [hI] at hq
    exact ⟨D, sosLocalityFaceShift v q, hq, (edge q).trans he⟩
  · rintro ⟨C, q, hq, he⟩
    obtain ⟨p, rfl⟩ := (sosLocalityFaceShift v).surjective q
    refine ⟨I C, p, ?_, (edge p).symm.trans he⟩
    change p ∈ auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (I C)
    rwa [hI]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Translation moves the projected window and acts bijectively on its
-- actual blocks. It transports the reconstructed history, preserves
-- excess, and translates the exact projected block footprint.
theorem auxiliaryLiftFirst_planarWindowBlock_equiv_translate
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex)) (v : Cube) :
    let ψ := planarHistory_referenceShift v φ
    let T' := translatedPattern (-diagProj v) T
    ∃ e : AuxiliaryLiftFirstPlanarWindowBlock φ T ≃ AuxiliaryLiftFirstPlanarWindowBlock ψ T',
      ∀ B, (e B).val.val = B.val.val.shift v ∧
        (e B).val.val.excess = B.val.val.excess ∧
        auxiliaryLiftFirstPlanarBlockFootprint ψ T' (e B) =
          translatedPattern (-diagProj v) (auxiliaryLiftFirstPlanarBlockFootprint φ T B) := by
  intro ψ T'
  let Sat (ζ : PlanarFootprintReference) (W : Finset (HexVertex × HexVertex))
      (H : InterfaceFinitePlanarHistory ζ) : Prop :=
    (auxiliaryLiftFirstPlanarExpandedGraph H).Connected ∧
      ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
        (triangleSupport W : Set HexVertex)
  let block (ζ : PlanarFootprintReference) (W : Finset (HexVertex × HexVertex)) :
      AuxiliaryLiftFirstPlanarWindowBlock ζ W ≃ {H : InterfaceFinitePlanarHistory ζ // Sat ζ W H} :=
    { toFun := fun B => ⟨B.val.val, B.val.property, B.property⟩
      invFun := fun H => ⟨⟨H.val, H.property.1⟩, H.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let d := diagProj v
  let back := edgeTranslationEquiv d
  have hs : Function.Surjective (translateHex d) := by
    intro x
    obtain ⟨p, hp⟩ := back.surjective (x, x)
    exact ⟨p.1, congrArg Prod.fst hp⟩
  have test (H : InterfaceFinitePlanarHistory φ) : Sat φ T H ↔ Sat ψ T' (H.shift v) := by
    obtain ⟨I, hI⟩ := auxiliaryLiftFirst_planarExpandedGraph_translate H v
    refine and_congr I.connected_iff ?_
    have subset (C : H.overlapGraph.ConnectedComponent) :
        projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
          (triangleSupport T : Set HexVertex) ↔
        projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (I C)) ⊆
          (triangleSupport T' : Set HexVertex) := by
      rw [hI, auxiliaryLiftFirst_projectedFootprint_preimage,
        auxiliaryLiftFirst_translatedPattern_support]
      exact hs.preimage_subset_preimage_iff.symm
    constructor
    · intro h C
      obtain ⟨D, rfl⟩ := I.surjective C
      exact (subset D).mp (h D)
    · exact fun h C => (subset C).mpr (h (I C))
  let E : {H : InterfaceFinitePlanarHistory φ // Sat φ T H} ≃
      {H : InterfaceFinitePlanarHistory ψ // Sat ψ T' H} :=
    (planarHistory_equiv_shift φ v).subtypeEquiv (fun H => by
      rw [planarHistory_equiv_shift_apply]
      exact test H)
  let e := (block φ T).trans (E.trans (block ψ T').symm)
  refine ⟨e, fun B => ?_⟩
  let H := B.val.val
  have hshift : (e B).val.val = H.shift v := planarHistory_equiv_shift_apply φ v H
  refine ⟨hshift, (congrArg InterfaceFinitePlanarHistory.excess hshift).trans (H.shift_excess v), ?_⟩
  obtain ⟨I, hI⟩ := auxiliaryLiftFirst_planarExpandedGraph_translate H v
  let forth := edgeTranslationEquiv (-d)
  have inv (p : HexVertex × HexVertex) : back (forth p) = p := by
    change translatedEdge d (translatedEdge (-d) p) = p
    simpa only [neg_neg] using translatedEdge_inverse (-d) p
  have edge (q : OrientedReferenceFace) :
      plaquetteEdge (sosLocalityFaceShift v q).1.1 (sosLocalityFaceShift v q).1.2 =
        back (plaquetteEdge q.1.1 q.1.2) := plaquetteEdge_translate q.1.1 v q.1.2
  ext p
  obtain ⟨a, rfl⟩ := forth.surjective p
  change forth a ∈ auxiliaryLiftFirstPlanarBlockFootprint ψ T' (e B) ↔
    forth a ∈ (auxiliaryLiftFirstPlanarBlockFootprint φ T B).map forth.toEmbedding
  have hT' : T' = T.map forth.toEmbedding := rfl
  simp only [auxiliaryLiftFirstPlanarBlockFootprint, hT', Finset.mem_filter, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]
  apply and_congr_right
  intro _
  rw [hshift]
  constructor
  · rintro ⟨C, q, hq, he⟩
    obtain ⟨D, rfl⟩ := I.surjective C
    rw [hI] at hq
    refine ⟨D, sosLocalityFaceShift v q, hq, ?_⟩
    rw [edge, he]
    exact inv a
  · rintro ⟨C, q, hq, he⟩
    obtain ⟨p, rfl⟩ := (sosLocalityFaceShift v).surjective q
    refine ⟨I C, p, ?_, back.injective ?_⟩
    · rwa [hI]
    · rw [inv, ← edge]
      exact he

end
end TiltedIsing.Impl.RG
