-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRawMasks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReadback
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedProjection
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFaceOrbits
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarMasks

/-! # Reverse periodization stays in the exact lifted window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

private theorem plaquetteIn_liftSupport_of_orbit (P : TorusPartialMatching Λ)
    {f g : OrientedReferenceFace} (h : cylOrientedFace G f = cylOrientedFace G g)
    (hg : ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftSupport) :
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
  obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G f g).mp h
  intro v hv
  change v ∈ projectedPlaquetteTriangles (g.1.1 + G p, g.1.2) at hv
  rw [mem_projectedPlaquetteTriangles_iff, plaquetteEdge_translate, diagProj_matchingPeriodHom] at hv
  rcases hv with rfl | rfl
  · exact liftSupport_translate P p.property (hg _ ((mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)))
  · exact liftSupport_translate P p.property (hg _ ((mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inr rfl)))

private theorem referenceTile_in_liftSupport (P : TorusPartialMatching Λ)
    (hM : P.ContainedIn S.planeMatching) (f : OrientedReferenceFace) (hf : f ∈ orientedReferenceFaces ρ)
    (v : HexVertex) (hv : v ∈ projectedPlaquetteTriangles f.1) (hvp : v ∈ P.liftSupport) :
    ∀ w ∈ projectedPlaquetteTriangles f.1, w ∈ P.liftSupport := by
  let M := S.planeMatching
  have mate {u : HexVertex} (hu : u ∈ P.liftSupport) : M.mate u ∈ P.liftSupport := by
    obtain ⟨i, hi⟩ := hu
    have he := congrArg (lozengeNeighbor u) (hM u i hi)
    change M.mate u = lozengeNeighbor u i at he
    change quotientHex Λ (M.mate u) ∈ P.support
    rw [he, ← quotientNeighbor_mk]
    exact ⟨i, P.paired _ _ hi⟩
  have hface := (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) f hf).2
  obtain ⟨p, hi, hc⟩ := matchingSurface_face M f.1.1 f.1.2 hface
  have he : plaquetteEdge f.1.1 f.1.2 = (blackVertex p, M.mate (blackVertex p)) := by
    rw [hc, ← hi, matchingFaceCube_edge]
  have both : blackVertex p ∈ P.liftSupport ∧ M.mate (blackVertex p) ∈ P.liftSupport := by
    rw [mem_projectedPlaquetteTriangles_iff, he] at hv
    rcases hv with h | h
    · change v = blackVertex p at h
      exact ⟨h ▸ hvp, mate (h ▸ hvp)⟩
    · change v = M.mate (blackVertex p) at h
      have h' := mate (h ▸ hvp : M.mate (blackVertex p) ∈ P.liftSupport)
      rw [M.involutive] at h'
      exact ⟨h', h ▸ hvp⟩
  intro w hw
  rw [mem_projectedPlaquetteTriangles_iff, he] at hw
  rcases hw with h | h
  · exact h.symm ▸ both.1
  · exact h.symm ▸ both.2

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- A planar history over an embedded window periodizes to a cylindrical
-- history whose revised expanded window lies over that same pattern.
theorem auxiliaryLiftFirst_periodizedHistory_window_subset
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root)
    (X : AuxiliaryInterfaceHistory S)
    (hT : X.history.lower.intermediate = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate)
    (hF : X.history.lower.finalSurface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState)
    (hI : X.history.interface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin
      ⟨H.interface.val, H.interface_relative_finite⟩) :
    auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport := by
  let L := X.history.lower
  let D := X.history.verticalDefects
  obtain ⟨O, R, V⟩ := auxiliaryLiftFirst_planarHistory_periodized_ownerMasks P hP hM root ht H hφ hW X hT hF hI
  obtain ⟨hO, hR, hV⟩ := auxiliaryLiftFirst_planarHistory_rawMasks_in_expanded H hW
  have sub {v : HexVertex} (hv : v ∈ P.liftComponent root) : v ∈ P.liftSupport := hv.1
  have outer (a : ↥L.outerDefects) (f : OrientedReferenceFace) (hf : f ∈ cylLiftFirstHistoryOuterFootprint L a) :
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
    obtain ⟨r, hr, _, _, _, he⟩ := O a
    obtain ⟨g, hg, hfg⟩ := he ▸ (show cylOrientedFace G f ∈ cylOrientedFace G ''
      cylLiftFirstFaces G 0 ρ a.val.support from ⟨f, hf, rfl⟩)
    exact plaquetteIn_liftSupport_of_orbit P hfg.symm (fun v hv => sub (hO r hr g hg v hv))
  have inner (a : ↥L.innerDefects) (f : OrientedReferenceFace) (hf : f ∈ cylLiftFirstHistoryInnerFootprint L a) :
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
    obtain ⟨r, hr, _, _, _, he⟩ := R a
    obtain ⟨g, hg, hfg⟩ := he ▸ (show cylOrientedFace G f ∈ cylOrientedFace G ''
      cylLiftFirstFaces G 1 L.intermediate a.val.support from ⟨f, hf, rfl⟩)
    exact plaquetteIn_liftSupport_of_orbit P hfg.symm (fun v hv => sub (hR r hr g hg v hv))
  have third (a : ↥D) (f : OrientedReferenceFace) (hf : f ∈ cylLiftFirstInterfaceBaseAssignedFootprint L D (.inr a)) :
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
    obtain ⟨r, hr, ha, hK, _, _⟩ := V a
    have he := cylLiftFirstFaces_image_eq G 2 ρ (auxiliaryReference_periodic S) a.val.connected ha
    change cylOrientedFace G '' cylLiftFirstFaces G 2 ρ a.val.support =
      cylOrientedFace G '' axisReferenceFootprint 2 ρ
        (nbhd2 (cylLiftedSupportComponent G 2 a.val.support r)) at he
    rw [hK, auxiliaryLiftFirst_planarCollarMask_eq_of_agreement 2 (φ.ends 2)
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 2)
      (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2) _
      (fun c hc => (hφ c hc).symm) (hV r hr)] at he
    obtain ⟨g, hg, hfg⟩ := he ▸ (show cylOrientedFace G f ∈ cylOrientedFace G ''
      cylLiftFirstFaces G 2 ρ a.val.support from ⟨f, hf, rfl⟩)
    exact plaquetteIn_liftSupport_of_orbit P hfg.symm (fun v hv => sub (hV r hr g hg v hv))
  have assigned (C : AuxiliaryLiftFirstBaseComponent X) (f : OrientedReferenceFace)
      (hf : f ∈ (cylLiftFirstInterfaceBaseFootprintComponents L D C).1) :
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
    obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hf
    rcases a with a | a
    · obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp ha
      rcases d with d | d
      · exact outer d f hd
      · obtain ⟨q, hq, hcar⟩ := Set.mem_iUnion₂.mp hd
        rcases hcar with ⟨rfl, _⟩ | ⟨a, _, ha⟩
        · exact inner d f hq
        · exact outer a f ha
    · exact third a f ha
  have cube (σ : SosFinitePlanarState φ.spin)
      (hs : ∀ c, σ.val c ≠ φ.spin c → IsWCube (P.liftComponent root) c)
      (c : Cube) (hc : auxiliaryLiftFirstPeriodizeStage G ρ φ.spin σ c ≠ ρ c)
      (v : HexVertex) (hv : v ∈ cubeProjectionTriangles c) : v ∈ P.liftSupport := by
    obtain ⟨p, hd⟩ := (auxiliaryLiftFirst_periodizeStage_change_iff σ c).mp hc
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    rw [show c = (c - G p) + G p from (sub_add_cancel _ _).symm, hexTri_translate,
      diagProj_matchingPeriodHom]
    exact liftSupport_translate P p.property (sub (hs _ hd j))
  intro v hv
  obtain ⟨C, f, hf, hv⟩ := Set.mem_iUnion.mp hv
  rw [auxiliaryLiftFirstExpandedFootprint_eq X C] at hf
  obtain ⟨href, u, hu, h⟩ := hf
  refine referenceTile_in_liftSupport P hM f href u hu ?_ v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)
  rcases h with ⟨q, hq, hu⟩ | ⟨c, hc, hu⟩
  · exact assigned C q hq u ((mem_projectedPlaquetteTriangles_iff _ _).mpr hu)
  · have hs := auxiliaryLiftFirst_planarHistory_changes_in_expanded H hW
    rcases liftFirst_restrictedChange_imp_anyStage X h₃ C c hc with hc | hc | hc
    · rw [hT] at hc
      exact cube H.lower.intermediate (fun d hd => hs d (Or.inl hd)) c hc u hu
    · rw [hF] at hc
      exact cube H.lower.finalState (fun d hd => hs d (Or.inr (Or.inl hd))) c hc u hu
    · rw [hI] at hc
      exact cube ⟨H.interface.val, H.interface_relative_finite⟩
        (fun d hd => hs d (Or.inr (Or.inr hd))) c hc u hu

end
end TiltedIsing.Impl.RG
