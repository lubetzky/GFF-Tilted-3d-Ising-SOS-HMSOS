-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedProjection
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOldFaceLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # Exact expanded orbit masks on copied matching cylinders -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem projectedFaces_shift (t : Cube) (f : OrientedReferenceFace) (v : HexVertex)
    (hv : v ∈ projectedPlaquetteTriangles f.1) :
    translateHex (diagProj t) v ∈ projectedPlaquetteTriangles (orientedFaceShift t f).1 := by
  exact (mem_projectedPlaquetteTriangles_translate t f.1 _).mpr ⟨v, hv, rfl⟩

private theorem projectedFaces_vertical (t : Cube) (ht : diagProj t = 0) (f : OrientedReferenceFace) :
    projectedPlaquetteTriangles (orientedFaceShift t f).1 = projectedPlaquetteTriangles f.1 := by
  change projectedPlaquetteTriangles (f.1.1 + t, f.1.2) = projectedPlaquetteTriangles f.1
  unfold projectedPlaquetteTriangles
  rw [plaquetteEdge_translate, ht]
  simp [translateHex]

private theorem projectedFaceSupport_image_subset {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) {D E : Set OrientedReferenceFace}
    (h : cylOrientedFace (matchingPeriodHom M) '' D ⊆ cylOrientedFace (matchingPeriodHom M) '' E) :
    quotientHex L '' projectedFootprintTriangleSupport D ⊆
      quotientHex L '' projectedFootprintTriangleSupport E := by
  rintro _ ⟨v, ⟨f, hf, hv⟩, rfl⟩
  obtain ⟨g, hg, he⟩ := h ⟨f, hf, rfl⟩
  obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift (matchingPeriodHom M) g f).mp he
  refine ⟨translateHex p.val v, ⟨_, hg, (mem_projectedPlaquetteTriangles_iff _ _).mp ?_⟩,
    quotientHex_translate_period p.property v⟩
  simpa only [diagProj_matchingPeriodHom] using
    projectedFaces_shift (matchingPeriodHom M p) f v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)

private theorem projectedReferenceFace_quotientSupport_of_one {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (P : TorusPartialMatching L) (hM : P.ContainedIn M)
    (f : OrientedReferenceFace) (hf : f ∈ orientedReferenceFaces (matchingSurface M))
    (v : HexVertex) (hv : v ∈ projectedPlaquetteTriangles f.1) (hvp : quotientHex L v ∈ P.support) :
    ∀ w ∈ projectedPlaquetteTriangles f.1, quotientHex L w ∈ P.support := by
  have mate {u : HexVertex} (hu : quotientHex L u ∈ P.support) : quotientHex L (M.mate u) ∈ P.support := by
    obtain ⟨i, hi⟩ := hu
    have he := congrArg (lozengeNeighbor u) (hM u i hi)
    change M.mate u = lozengeNeighbor u i at he
    rw [he, ← quotientNeighbor_mk]
    exact ⟨i, P.paired _ _ hi⟩
  have hface := (orientedReferenceFace_positive_of_monotone _
    (isMonotoneSurface_of_monotone3 (matchingSurface_monotone M)) f hf).2
  obtain ⟨p, hi, hc⟩ := matchingSurface_face M f.1.1 f.1.2 hface
  have he : plaquetteEdge f.1.1 f.1.2 = (blackVertex p, M.mate (blackVertex p)) := by
    rw [hc, ← hi, matchingFaceCube_edge]
  have both : quotientHex L (blackVertex p) ∈ P.support ∧
      quotientHex L (M.mate (blackVertex p)) ∈ P.support := by
    rcases (mem_projectedPlaquetteTriangles_iff f.1 v).mp hv with h | h
    · rw [he] at h
      change v = blackVertex p at h
      exact ⟨h ▸ hvp, mate (h ▸ hvp)⟩
    · rw [he] at h
      change v = M.mate (blackVertex p) at h
      have h' : quotientHex L (M.mate (blackVertex p)) ∈ P.support := h ▸ hvp
      have hm := mate h'
      rw [M.involutive (blackVertex p)] at hm
      exact ⟨hm, h'⟩
  intro w hw
  rcases (mem_projectedPlaquetteTriangles_iff f.1 w).mp hw with h | h
  · rw [he] at h
    change w = blackVertex p at h
    exact h.symm ▸ both.1
  · rw [he] at h
    change w = M.mate (blackVertex p) at h
    exact h.symm ▸ both.2

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

private def expandedGenerators (C : AuxiliaryLiftFirstBaseComponent X) : Set HexVertex :=
  projectedFootprintTriangleSupport
    (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1 ∪
    projectCubeSet {c | auxiliaryLiftFirstRestrictedStageChange X C c}

private theorem expandedGenerators_shift (h₃ : AuxiliarySectorVerticalActive S)
    (C : AuxiliaryLiftFirstBaseComponent X) (p : L) (v : HexVertex)
    (hv : v ∈ expandedGenerators X C) : translateHex p.val v ∈ expandedGenerators X C := by
  rcases hv with ⟨f, hf, hv⟩ | ⟨c, hc, hv⟩
  · obtain ⟨d, hd, hdf⟩ := Set.mem_iUnion₂.mp hf
    refine Or.inl ⟨orientedFaceShift (G p) f,
      Set.mem_iUnion₂.mpr ⟨d, hd, liftFirst_baseAssigned_shift X d p f hdf⟩,
      (mem_projectedPlaquetteTriangles_iff _ _).mp ?_⟩
    exact diagProj_matchingPeriodHom S.planeMatching p ▸
      projectedFaces_shift (G p) f v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)
  · obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    refine Or.inr ⟨c + G p, (liftFirst_restrictedChange_shift_iff X h₃ C c p).mpr hc, ?_⟩
    have he : hexTri (c + G p) j = translateHex p.val (hexTri c j) := by
      change hexTri (c + matchingPeriodHom S.planeMatching p) j = _
      rw [hexTri_translate, diagProj_matchingPeriodHom]
    rw [← he]
    exact hexTri_mem_projection _ _

private theorem expandedFootprint_mem_iff_quotientGenerators (h₃ : AuxiliarySectorVerticalActive S)
    (C : AuxiliaryLiftFirstBaseComponent X) (f : OrientedReferenceFace) :
    f ∈ cylLiftFirstInterfaceExpandedFootprint X.history C ↔
      f ∈ orientedReferenceFaces (auxiliaryReference S) ∧
        ∃ v ∈ projectedPlaquetteTriangles f.1, quotientHex L v ∈ quotientHex L '' expandedGenerators X C := by
  rw [auxiliaryLiftFirstExpandedFootprint_eq]
  change (_ ∧ ∃ v ∈ projectedPlaquetteTriangles f.1, v ∈ expandedGenerators X C) ↔ _
  apply and_congr_right
  intro _
  apply exists_congr
  intro v
  refine and_congr_right (fun _ => ⟨fun hv => ⟨v, hv, rfl⟩, ?_⟩)
  rintro ⟨w, hw, he⟩
  obtain ⟨h, hc⟩ := (quotientHex_eq_iff L v w).mp he.symm
  let p : L := ⟨v.1 - w.1, h⟩
  have he' : translateHex p.val w = v := Prod.ext (by change w.1 + (v.1 - w.1) = v.1; abel) hc.symm
  exact he' ▸ expandedGenerators_shift X h₃ C p w hw

private theorem expandedFootprint_shift (h₃ : AuxiliarySectorVerticalActive S)
    (C : AuxiliaryLiftFirstBaseComponent X) (p : L) (f : OrientedReferenceFace)
    (hf : f ∈ cylLiftFirstInterfaceExpandedFootprint X.history C) :
    orientedFaceShift (G p) f ∈ cylLiftFirstInterfaceExpandedFootprint X.history C := by
  rw [auxiliaryLiftFirstExpandedFootprint_eq] at hf ⊢
  obtain ⟨href, v, hv, hgen⟩ := hf
  refine ⟨orientedFace_shift_mem (auxiliaryReference_periodic S) p f href,
    translateHex p.val v, ?_, expandedGenerators_shift X h₃ C p v hgen⟩
  exact diagProj_matchingPeriodHom S.planeMatching p ▸ projectedFaces_shift (G p) f v hv

/-- Corresponding isolated components have the same exact expanded masks
when both are read on the shared window lift (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_expandedMasks
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let t := A - B
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ Q : AuxiliaryLiftFirstBaseComponent X ≃ AuxiliaryLiftFirstBaseComponent Y,
        ∀ C, AuxiliaryLiftFirstRootedFaceCopy G G' W t
          (cylOrientedFace G '' cylLiftFirstInterfaceExpandedFootprint X.history C)
          (cylOrientedFace G' '' cylLiftFirstInterfaceExpandedFootprint Y.history (Q C)) := by
  intro S' G' a b A B t W
  obtain ⟨Y, hH, hJ, hI, eBase, masks, cubes⟩ :=
    auxiliaryLiftFirst_historyCopy_expandedCubeProjection X P hP root hM hW N hN h₃M h₃N height
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  have refCopy (c : Cube) (hc : MeetsW W c) :
      auxiliaryReference S' (c + t) = auxiliaryReference S c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change auxiliaryReference S (c + A - A) = auxiliaryReference S' (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  refine ⟨Y, hH, hJ, hI, eBase.connectedComponentEquiv, ?_⟩
  intro C
  let C' := eBase.connectedComponentEquiv C
  let K := cylLiftFirstInterfaceExpandedFootprint X.history C
  let K' := cylLiftFirstInterfaceExpandedFootprint Y.history C'
  let D := (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1
  let D' := (cylLiftFirstInterfaceBaseFootprintComponents Y.history.lower Y.history.verticalDefects C').1
  obtain ⟨E, anchor, hE, hE'⟩ := masks C
  have he := subset_antisymm (projectedFaceSupport_image_subset S.planeMatching hE.le)
    (projectedFaceSupport_image_subset S.planeMatching hE.ge)
  have he' := subset_antisymm (projectedFaceSupport_image_subset S'.planeMatching hE'.le)
    (projectedFaceSupport_image_subset S'.planeMatching hE'.ge)
  have vert : projectedFootprintTriangleSupport (orientedFaceShift t '' E) =
      projectedFootprintTriangleSupport E := by
    ext v
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩
      exact ⟨f, hf, (mem_projectedPlaquetteTriangles_iff _ _).mp (projectedFaces_vertical t ht f ▸
        (mem_projectedPlaquetteTriangles_iff _ _).mpr hv)⟩
    · rintro ⟨f, hf, hv⟩
      exact ⟨orientedFaceShift t f, ⟨f, hf, rfl⟩, (mem_projectedPlaquetteTriangles_iff _ _).mp
        ((projectedFaces_vertical t ht f).symm ▸ (mem_projectedPlaquetteTriangles_iff _ _).mpr hv)⟩
  have hsupp : quotientHex L '' expandedGenerators X C = quotientHex L '' expandedGenerators Y C' := by
    simp only [expandedGenerators, Set.image_union]
    exact congrArg₂ Set.union
      (he.trans ((congrArg (fun R => quotientHex L '' R) vert).symm.trans he'.symm)) (cubes C)
  have inside : quotientHex L '' expandedGenerators X C ⊆ P.support := by
    rw [expandedGenerators, Set.image_union, he]
    rintro q (hq | hq)
    · obtain ⟨v, ⟨f, hf, hv⟩, rfl⟩ := hq
      exact (anchor f hf v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)).1
    · obtain ⟨v, ⟨c, hc, hv⟩, rfl⟩ := hq
      apply hW
      rcases liftFirst_restrictedChange_imp_anyStage X h₃M C c hc with h | h | h
      · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inl rfl) c h hv
      · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inr (Or.inl rfl)) c h hv
      · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inr (Or.inr rfl)) c h hv
  let V := {f ∈ K | ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W}
  have shift (f : OrientedReferenceFace) (hf : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
      f ∈ K ↔ orientedFaceShift t f ∈ K' := by
    change f ∈ cylLiftFirstInterfaceExpandedFootprint X.history C ↔
      orientedFaceShift t f ∈ cylLiftFirstInterfaceExpandedFootprint Y.history C'
    rw [expandedFootprint_mem_iff_quotientGenerators X h₃M C,
      expandedFootprint_mem_iff_quotientGenerators Y h₃N C', projectedFaces_vertical t ht f]
    change (_ ∧ ∃ v ∈ projectedPlaquetteTriangles f.1, quotientHex L v ∈ quotientHex L '' expandedGenerators X C) ↔
      (_ ∧ ∃ v ∈ projectedPlaquetteTriangles f.1, quotientHex L v ∈ quotientHex L '' expandedGenerators Y C')
    rw [← hsupp]
    exact and_congr (liftFirst_orientedFace_mem_iff_of_copy _ _ t refCopy f hf) Iff.rfl
  refine ⟨V, fun _ hf => hf.2, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hh := (expandedFootprint_mem_iff_quotientGenerators X h₃M C f).mp hf
      obtain ⟨v, hv, hvg⟩ := hh.2
      obtain ⟨p, he, ha⟩ := supportedFace_lifts S.planeMatching P hP root f
        (projectedReferenceFace_quotientSupport_of_one S.planeMatching P hM f hh.1 v hv (inside hvg))
      exact ⟨orientedFaceShift (G p) f, ⟨expandedFootprint_shift X h₃M C p f hf, ha⟩, he⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf.1, rfl⟩
  · ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hh := (expandedFootprint_mem_iff_quotientGenerators Y h₃N C' f).mp hf
      obtain ⟨v, hv, hvg⟩ := hh.2
      obtain ⟨p, he, ha⟩ := supportedFace_lifts S'.planeMatching P hP root f
        (projectedReferenceFace_quotientSupport_of_one S'.planeMatching P hN f hh.1 v hv (inside (hsupp.symm ▸ hvg)))
      let g := orientedFaceShift (G' p) f
      obtain ⟨u, hu⟩ := (orientedFaceShift t).surjective g
      have huW : ∀ v ∈ projectedPlaquetteTriangles u.1, v ∈ W := by
        intro v hv
        apply ha v
        change v ∈ projectedPlaquetteTriangles g.1
        rw [← hu, projectedFaces_vertical t ht u]
        exact hv
      have huK := (shift u huW).mpr (hu.symm ▸ expandedFootprint_shift Y h₃N C' p f hf)
      exact ⟨g, ⟨u, ⟨huK, huW⟩, hu⟩, he⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨_, (shift f hf.2).mp hf.1, rfl⟩

end TiltedIsing.Impl.RG
