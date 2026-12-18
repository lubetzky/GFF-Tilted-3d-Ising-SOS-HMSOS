-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchSwap
import TiltedIsing.Impl.Interface.InterfacePlanarSwapGraph

/-! # Expanded block masks under the planar continuation swap -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem planarClosure_covers (φ : PlanarFootprintReference) (V : Set HexVertex) :
    V ⊆ projectedFootprintTriangleSupport (interfaceReferenceTilingClosure φ.spin V) := by
  intro v hv
  obtain ⟨_, ⟨⟨q, rfl⟩, hq⟩, _⟩ := φ.isPerfectMatching.2 v
  have hor : (q.val, true) ∈ orientedReferenceFaces φ.spin := by
    refine ⟨?_, q.property.1⟩
    change φ.spin q.val.1 ≠ φ.spin (q.val.1 + TiltedIsing.unitVec q.val.2)
    rw [q.property.1, q.property.2]
    decide
  exact ⟨(q.val, true), ⟨hor, v, (mem_projectedPlaquetteTriangles_iff _ _).mpr hq, hv⟩, hq⟩

private theorem incidentReferenceBond_in_tiles (φ : PlanarFootprintReference)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ.tiling)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.spin)
    (v : HexVertex) (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hv : v ∈ (triangleSupport T : Set HexVertex)) :
    IsWBond (triangleSupport T : Set HexVertex) q.1 := by
  obtain ⟨e, he, hi⟩ := (mem_triangleSupport_iff _ _).mp hv
  obtain ⟨_, _, unique⟩ := φ.isPerfectMatching.2 v
  have face := (orientedReferenceFace_positive_of_monotone _ (isMonotoneSurface_of_monotone3 φ.monotone)
    q hq).2
  have hh : plaquetteEdge q.1.1 q.1.2 = e :=
    (unique _ ⟨⟨⟨q.1, face⟩, rfl⟩, (mem_projectedPlaquetteTriangles_iff _ _).mp hvq⟩).trans
      (unique _ ⟨hT he, hi⟩).symm
  intro w hw
  exact (mem_triangleSupport_iff _ _).mpr ⟨e, he, hh ▸ (mem_projectedPlaquetteTriangles_iff _ _).mp hw⟩

private theorem planarClosure_eq_of_patch_agreement (φ ψ : PlanarFootprintReference)
    (T : Finset (HexVertex × HexVertex)) (hφ : (T : Set _) ⊆ φ.tiling)
    (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (V : Set HexVertex) (hV : V ⊆ (triangleSupport T : Set HexVertex)) :
    interfaceReferenceTilingClosure ψ.spin V = interfaceReferenceTilingClosure φ.spin V := by
  have sub (α γ : PlanarFootprintReference) (ha : (T : Set _) ⊆ α.tiling)
      (h : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → α.spin c = γ.spin c) :
      interfaceReferenceTilingClosure α.spin V ⊆ interfaceReferenceTilingClosure γ.spin V := by
    rintro q ⟨hq, v, hvq, hv⟩
    obtain ⟨hl, hr⟩ := meetsW_of_face (incidentReferenceBond_in_tiles α T ha q hq v hvq (hV hv))
    exact ⟨(orientedReferenceFaces_mem_congr _ _ _ (h _ hl) (h _ hr)).mp hq, v, hvq, hv⟩
  exact Set.Subset.antisymm (sub ψ φ hψ (fun c hc => (agree c hc).symm)) (sub φ ψ hφ agree)

private theorem planarSwap_baseChange_eq {φ ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (C : H.overlapGraph.ConnectedComponent) :
    let H' := interfacePlanarSwap_history H P hP hψP hD
    let g := interfacePlanarSwap_graphIso H P hP hψP hD
    {c | auxiliaryLiftFirstPlanarBaseChange H' (g.connectedComponentEquiv C) c} =
      {c | auxiliaryLiftFirstPlanarBaseChange H C c} := by
  intro H' g
  let E : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstPlanarOwner H' :=
    Equiv.sumCongr (H.lower.rebaseDefectEquiv ψ P hP hψP)
      (interfacePlanarSwap_verticalEquiv H P hP hψP hD)
  have comp (d : AuxiliaryLiftFirstPlanarOwner H) :
      auxiliaryLiftFirstPlanarOwnerBaseComponent H' (E d) =
        g.connectedComponentEquiv (auxiliaryLiftFirstPlanarOwnerBaseComponent H d) := by
    cases d with
    | inl d => rfl
    | inr d => rfl
  have changed (d : AuxiliaryLiftFirstPlanarOwner H) (c : Cube) :
      auxiliaryLiftFirstPlanarOwnerChange H' (E d) c ↔ auxiliaryLiftFirstPlanarOwnerChange H d c := by
    rcases d with (a | a) | a
    · exact Set.ext_iff.mp (H.lower.rebaseOuterEquiv_changes ψ P hP hψP a) c
    · exact Set.ext_iff.mp (H.lower.rebaseInnerEquiv_changes ψ P hP hψP a) c
    · exact Set.ext_iff.mp (interfacePlanarSwap_defect_changes H P hP hψP a (hD a)) c
  ext c
  change (∃ d, auxiliaryLiftFirstPlanarOwnerBaseComponent H' d = g.connectedComponentEquiv C ∧
      auxiliaryLiftFirstPlanarOwnerChange H' d c) ↔
    (∃ d, auxiliaryLiftFirstPlanarOwnerBaseComponent H d = C ∧ auxiliaryLiftFirstPlanarOwnerChange H d c)
  constructor
  · rintro ⟨d, hd, hc⟩
    obtain ⟨a, rfl⟩ := E.surjective d
    exact ⟨a, g.connectedComponentEquiv.injective ((comp a).symm.trans hd), (changed a c).mp hc⟩
  · rintro ⟨a, rfl, hc⟩
    exact ⟨E a, comp a, (changed a c).mpr hc⟩

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On a common aligned planar window the existing three-stage swap applies
-- to every actual lift-first block. It preserves all expanded component
-- masks, their overlap graph, and the exact block tile footprint.
theorem auxiliaryLiftFirst_planarWindowBlock_expansion_of_patch_agreement
    (φ ψ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hTφ : (T : Set _) ⊆ φ.tiling) (hTψ : (T : Set _) ⊆ ψ.tiling)
    (B : AuxiliaryLiftFirstPlanarWindowBlock φ T)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    let P := orientedReferenceFaces φ.spin ∩ orientedReferenceFaces ψ.spin
    ∃ (H : InterfacePlanarPatternHistory φ P)
      (B' : AuxiliaryLiftFirstPlanarWindowBlock ψ T),
      H.val = B.val.val ∧
      B'.val.val = (interfacePlanarSwap_equiv φ ψ P Set.inter_subset_left Set.inter_subset_right H).val ∧
      B'.val.val.excess = B.val.val.excess ∧
      auxiliaryLiftFirstPlanarBlockFootprint ψ T B' = auxiliaryLiftFirstPlanarBlockFootprint φ T B ∧
      ∀ c, MeetsW (triangleSupport T : Set HexVertex) c →
        B'.val.val.lower.intermediate.val c = B.val.val.lower.intermediate.val c ∧
        B'.val.val.lower.finalState.val c = B.val.val.lower.finalState.val c ∧
        B'.val.val.interface.val c = B.val.val.interface.val c := by
  intro P
  obtain ⟨⟨H, hP, hD⟩, he, hE, htrace⟩ :=
    auxiliaryLiftFirst_planarWindowBlock_swap_of_patch_agreement φ ψ T B agree
  change H = B.val.val at he
  subst H
  let H := B.val.val
  let H' := interfacePlanarSwap_history H P hP Set.inter_subset_right hD
  let g := interfacePlanarSwap_graphIso H P hP Set.inter_subset_right hD
  let e := g.connectedComponentEquiv
  have expanded (C : H.overlapGraph.ConnectedComponent) :
      auxiliaryLiftFirstPlanarExpandedComponent H' (e C) =
        auxiliaryLiftFirstPlanarExpandedComponent H C := by
    let V := projectedFootprintTriangleSupport (H.componentFootprint C) ∪
      projectCubeSet {c | auxiliaryLiftFirstPlanarBaseChange H C c}
    have hV := (planarClosure_covers φ V).trans (B.property C)
    unfold auxiliaryLiftFirstPlanarExpandedComponent
    rw [interfacePlanarSwap_componentFootprint H P hP Set.inter_subset_right hD,
      planarSwap_baseChange_eq H P hP Set.inter_subset_right hD]
    exact planarClosure_eq_of_patch_agreement φ ψ T hTφ hTψ agree V hV
  let g' : auxiliaryLiftFirstPlanarExpandedGraph H ≃g auxiliaryLiftFirstPlanarExpandedGraph H' :=
    { toEquiv := e
      map_rel_iff' := by
        intro C D
        change (e C ≠ e D ∧
          (auxiliaryLiftFirstPlanarExpandedComponent H' (e C) ∩
            auxiliaryLiftFirstPlanarExpandedComponent H' (e D)).Nonempty) ↔ _
        exact and_congr (not_congr e.injective.eq_iff) (by rw [expanded, expanded]) }
  let B' : AuxiliaryLiftFirstPlanarWindowBlock ψ T :=
    ⟨⟨H', g'.connected_iff.mp B.val.property⟩, fun C => by
      obtain ⟨D, rfl⟩ := e.surjective C
      rw [expanded]
      exact B.property D⟩
  refine ⟨⟨H, hP, hD⟩, B', rfl, rfl, hE, ?_, htrace⟩
  ext w
  simp only [auxiliaryLiftFirstPlanarBlockFootprint, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨C, q, hq, h⟩
    obtain ⟨D, rfl⟩ := e.surjective C
    exact ⟨D, q, expanded D ▸ hq, h⟩
  · rintro ⟨C, q, hq, h⟩
    exact ⟨e C, q, (expanded C).symm ▸ hq, h⟩

end
end TiltedIsing.Impl.RG
