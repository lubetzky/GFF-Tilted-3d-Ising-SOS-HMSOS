-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarCarrying
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalized
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFaceOrbits
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedProjection
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryNormalizedCopy
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSorting
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRestriction
import TiltedIsing.Impl.Sos.SmallLocalitySupport
import TiltedIsing.Impl.Lozenge.TorusGraph
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Tiling closure on a chosen embedded lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion

private theorem matchingMate_in_sheet {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (P : TorusPartialMatching L) (hM : P.ContainedIn M)
    (root : P.liftSupport) {v : HexVertex} (hv : v ∈ P.liftComponent root) :
    M.mate v ∈ P.liftComponent root := by
  obtain ⟨i, hi⟩ := hv.1
  refine liftComponent_closed P root hv ?_ (M.adjacent v)
  change quotientHex L (M.mate v) ∈ P.support
  refine ⟨i, ?_⟩
  have he : M.mate v = lozengeNeighbor v i := congrArg (lozengeNeighbor v) (hM v i hi)
  rw [he, ← quotientNeighbor_mk]
  exact P.paired _ _ hi

private theorem referenceFace_in_sheet {S : InterfaceMatchingSector}
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles q.1) (hW : v ∈ P.liftComponent root) :
    IsWBond (P.liftComponent root) q.1 := by
  let M := S.planeMatching
  obtain ⟨_, hf⟩ := orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) q hq
  obtain ⟨p, hi, hc⟩ := matchingSurface_face M q.1.1 q.1.2 hf
  have htri (w : HexVertex) :
      w ∈ projectedPlaquetteTriangles q.1 ↔ w = blackVertex p ∨ w = M.mate (blackVertex p) := by
    rw [mem_projectedPlaquetteTriangles_iff, hc, ← hi, matchingFaceCube_edge]
  have hBlack : blackVertex p ∈ P.liftComponent root := by
    rcases (htri v).mp hv with h | h
    · exact h ▸ hW
    · have hm := matchingMate_in_sheet M P hM root (h ▸ hW)
      rwa [M.involutive] at hm
  intro w hw
  rcases (htri w).mp hw with rfl | rfl
  · exact hBlack
  · exact matchingMate_in_sheet M P hM root hBlack

private theorem planarReferenceFace_eq_of_incident (φ : PlanarFootprintReference)
    {q r : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces φ.spin)
    (hr : r ∈ orientedReferenceFaces φ.spin) (v : HexVertex)
    (hvq : v ∈ projectedPlaquetteTriangles q.1) (hvr : v ∈ projectedPlaquetteTriangles r.1) :
    q = r := by
  have hm := isMonotoneSurface_of_monotone3 φ.monotone
  obtain ⟨hqSign, hqSurf⟩ := orientedReferenceFace_positive_of_monotone _ hm q hq
  obtain ⟨hrSign, hrSurf⟩ := orientedReferenceFace_positive_of_monotone _ hm r hr
  let a : SurfacePlaquette φ.spin := ⟨q.1, hqSurf⟩
  let b : SurfacePlaquette φ.spin := ⟨r.1, hrSurf⟩
  obtain ⟨_, _, unique⟩ := φ.isPerfectMatching.2 v
  have ha := unique (surfacePlaquetteEdge φ.spin a)
    ⟨⟨a, rfl⟩, (mem_projectedPlaquetteTriangles_iff _ _).mp hvq⟩
  have hb := unique (surfacePlaquetteEdge φ.spin b)
    ⟨⟨b, rfl⟩, (mem_projectedPlaquetteTriangles_iff _ _).mp hvr⟩
  exact Prod.ext (congrArg Subtype.val ((monotoneSurface_isPerfectMatching _ φ.monotone φ.ends).1
    (ha.trans hb.symm))) (hqSign.trans hrSign.symm)

private theorem referenceTilingClosure_eq_of_planarAgreement {S : InterfaceMatchingSector}
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (φ : PlanarFootprintReference)
    (trace : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (V : Set HexVertex) (hV : V ⊆ P.liftComponent root) :
    interfaceReferenceTilingClosure φ.spin V = interfaceReferenceTilingClosure (auxiliaryReference S) V := by
  have agrees {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
      {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1) (hv : v ∈ V) :
      q ∈ orientedReferenceFaces φ.spin := by
    obtain ⟨hl, hr⟩ := meetsW_of_face (referenceFace_in_sheet P hM root hq hvq (hV hv))
    exact (orientedReferenceFaces_mem_congr _ _ q (trace _ hl) (trace _ hr)).mpr hq
  ext q
  constructor
  · rintro ⟨hq, v, hvq, hv⟩
    obtain ⟨r, hr, hvr⟩ := auxiliaryReference_covers_triangle S v
    have he := planarReferenceFace_eq_of_incident φ hq (agrees hr hvr hv) v hvq hvr
    exact ⟨he.symm ▸ hr, v, hvq, hv⟩
  · rintro ⟨hq, v, hvq, hv⟩
    exact ⟨agrees hq hvq hv, v, hvq, hv⟩

private theorem referenceTilingClosure_orbit_eq_of_quotientImage {S : InterfaceMatchingSector}
    (V V' : Set HexVertex)
    (he : quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' V =
      quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' V') :
    let G := auxiliaryPeriodMap S
    cylOrientedFace G '' interfaceReferenceTilingClosure (auxiliaryReference S) V =
      cylOrientedFace G '' interfaceReferenceTilingClosure (auxiliaryReference S) V' := by
  intro G
  have sub (A B : Set HexVertex)
      (hAB : quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' A ⊆
        quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' B) :
      cylOrientedFace G '' interfaceReferenceTilingClosure (auxiliaryReference S) A ⊆
        cylOrientedFace G '' interfaceReferenceTilingClosure (auxiliaryReference S) B := by
    rintro _ ⟨f, ⟨hf, v, hvf, hv⟩, rfl⟩
    obtain ⟨w, hw, hπ⟩ := hAB ⟨v, hv, rfl⟩
    obtain ⟨hper, hcolor⟩ := (quotientHex_eq_iff _ w v).mp hπ
    let d : diagonalLattice S.n S.Θ₁ S.Θ₂ := ⟨w.1 - v.1, hper⟩
    have hwv : translateHex d.val v = w :=
      Prod.ext (by change v.1 + (w.1 - v.1) = w.1; abel) hcolor.symm
    let g := orientedFaceShift (G d) f
    have hfg : cylOrientedFace G g = cylOrientedFace G f :=
      (liftFirst_cylOrientedFace_eq_iff_exists_shift G g f).mpr ⟨d, rfl⟩
    have hvg : w ∈ projectedPlaquetteTriangles g.1 := by
      change w ∈ (projectedPlaquetteTriangles (interfaceTranslateBond (G d) f.1) : Set HexVertex)
      rw [projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom]
      exact ⟨v, hvf, hwv.symm⟩
    exact ⟨g, ⟨orientedFace_shift_mem (auxiliaryReference_periodic S) d f hf, w, hvg, hw⟩, hfg⟩
  exact subset_antisymm (sub V V' he.subset) (sub V' V he.symm.subset)

/-- The projected triangle support of two matched face readouts has the
same quotient image, even when one set contains whole period orbits. -/
private theorem planarReadout_triangleImage {S : InterfaceMatchingSector} {W : Set HexVertex}
    {A B : Set OrientedReferenceFace} (r : AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W A B) :
    let π := quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂)
    π '' projectedFootprintTriangleSupport A = π '' projectedFootprintTriangleSupport B := by
  intro π
  have tile {a b : OrientedReferenceFace}
      (h : cylOrientedFace (auxiliaryPeriodMap S) a = cylOrientedFace (auxiliaryPeriodMap S) b) :
      π '' (projectedPlaquetteTriangles a.1 : Set HexVertex) =
        π '' (projectedPlaquetteTriangles b.1 : Set HexVertex) := by
    obtain ⟨d, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift (auxiliaryPeriodMap S) a b).mp h
    change π '' (projectedPlaquetteTriangles (interfaceTranslateBond (auxiliaryPeriodMap S d) b.1) :
      Set HexVertex) = _
    rw [projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom]
    ext u
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (quotientHex_translate_period d.property v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨translateHex d.val v, ⟨v, hv, rfl⟩, quotientHex_translate_period d.property v⟩
  have sub (A B : Set OrientedReferenceFace)
      (hAB : cylOrientedFace (auxiliaryPeriodMap S) '' A ⊆ cylOrientedFace (auxiliaryPeriodMap S) '' B) :
      π '' projectedFootprintTriangleSupport A ⊆ π '' projectedFootprintTriangleSupport B := by
    rintro _ ⟨v, ⟨q, hq, hv⟩, rfl⟩
    obtain ⟨r, hr, hqr⟩ := hAB ⟨q, hq, rfl⟩
    have hv' : π v ∈ π '' (projectedPlaquetteTriangles r.1 : Set HexVertex) := by
      rw [tile hqr]
      exact ⟨v, (mem_projectedPlaquetteTriangles_iff _ _).mpr hv, rfl⟩
    obtain ⟨w, hw, he⟩ := hv'
    exact ⟨w, ⟨r, hr, (mem_projectedPlaquetteTriangles_iff _ _).mp hw⟩, he⟩
  exact subset_antisymm (sub A B r.1.subset) (sub B A r.1.symm.subset)

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The actual planar
-- base component has the same reference tiling closure of its old
-- triangle support as the cylindrical base component, in quotient orbits.
theorem auxiliaryLiftFirst_exists_planarHistory_baseClosure {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    let G := auxiliaryPeriodMap S
    ∃ (φ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory φ)
      (eBase : H.overlapGraph ≃g cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects),
      ∀ C, cylOrientedFace G '' interfaceReferenceTilingClosure φ.spin
          (projectedFootprintTriangleSupport (H.componentFootprint C)) =
        cylOrientedFace G '' interfaceReferenceTilingClosure (auxiliaryReference S)
          (projectedFootprintTriangleSupport (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower
            X.history.verticalDefects (eBase.connectedComponentEquiv C)).1) := by
  intro G
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S P root ht
  obtain ⟨H, trace, _, eBase, _, _, _, _, read⟩ :=
    auxiliaryLiftFirst_planarHistory_baseGraph_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  refine ⟨φ, H, eBase, ?_⟩
  intro C
  have inside : projectedFootprintTriangleSupport (H.componentFootprint C) ⊆ P.liftComponent root := by
    rintro v ⟨f, hf, hv⟩
    exact (read C).2 f hf v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)
  rw [referenceTilingClosure_eq_of_planarAgreement P hM root φ (fun c hc => (trace c hc).1) _ inside]
  exact referenceTilingClosure_orbit_eq_of_quotientImage _ _ (planarReadout_triangleImage (read C))

private theorem referenceChangeTriangleImage_of_planarStage {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (φ τ : Cube → Bool)
    (hs : {c | τ c ≠ φ c} = {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}) :
    let π := quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂)
    π '' projectCubeSet {c | τ c ≠ φ c} = π '' projectCubeSet {c | σ c ≠ auxiliaryReference S c} := by
  intro π
  let G := auxiliaryPeriodMap S
  have per : CylPeriodic G σ := by
    rcases hσ with rfl | rfl | rfl
    · exact X.history.lower.intermediatePeriodic.1
    · exact X.history.lower.finalPeriodic.1
    · exact X.history.interfaceAdmissible.1
  rw [hs]
  ext q
  constructor
  · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
    exact ⟨v, ⟨c, hc.2, hv⟩, rfl⟩
  · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
    obtain ⟨d, hd⟩ := liftFirst_stageChange_lifts X P hP root hW σ hσ c hc
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    have hchange : σ (c + G d) ≠ auxiliaryReference S (c + G d) := by
      rwa [per d c, auxiliaryReference_periodic S d c]
    refine ⟨hexTri (c + G d) j, ⟨c + G d, ⟨hd, hchange⟩, hexTri_mem_projection _ j⟩, ?_⟩
    change quotientHex _ (hexTri (c + auxiliaryPeriodMap S d) j) = _
    rw [hexTri_translate, diagProj_matchingPeriodHom, quotientHex_translate_period d.property]

private theorem cylinderExpandedUnion_eq_expandedFootprintFromData {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S) :
    let L := X.history.lower
    let F := X.history.verticalDefects
    (⋃ C : AuxiliaryLiftFirstBaseComponent X, cylLiftFirstInterfaceExpandedFootprint X.history C) =
      interfaceExpandedFootprintFromData (auxiliaryReference S)
        (⋃ C : AuxiliaryLiftFirstBaseComponent X, (cylLiftFirstInterfaceBaseFootprintComponents L F C).1)
        L.intermediate L.finalSurface X.history.interface := by
  intro L F
  ext f
  constructor
  · intro hf
    obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hf
    rw [auxiliaryLiftFirstExpandedFootprint_eq X C] at hC
    obtain ⟨hf, v, hv, h⟩ := hC
    refine ⟨hf, v, hv, ?_⟩
    rcases h with ⟨q, hq, hqv⟩ | ⟨c, hc, hcv⟩
    · exact Or.inl (Or.inl (Or.inl ⟨q, Set.mem_iUnion.mpr ⟨C, hq⟩, hqv⟩))
    · rcases liftFirst_restrictedChange_imp_anyStage X h₃ C c hc with h | h | h
      · exact Or.inl (Or.inl (Or.inr ⟨c, h, hcv⟩))
      · exact Or.inl (Or.inr ⟨c, h, hcv⟩)
      · exact Or.inr ⟨c, h, hcv⟩
  · rintro ⟨hf, v, hv, (((⟨q, hq, hqv⟩ | ⟨c, hc, hcv⟩) | ⟨c, hc, hcv⟩) | ⟨c, hc, hcv⟩)⟩
    · obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨C, ⟨hf, v, hv, Or.inl (Or.inl (Or.inl ⟨q, hC, hqv⟩))⟩⟩
    · exact Set.mem_iUnion.mpr
        (auxiliaryLiftFirstHistory_stageChange_mem_expandedFootprint X _ (Or.inl rfl) c hc hf hv hcv)
    · exact Set.mem_iUnion.mpr
        (auxiliaryLiftFirstHistory_stageChange_mem_expandedFootprint X _ (Or.inr (Or.inl rfl)) c hc hf hv hcv)
    · exact Set.mem_iUnion.mpr
        (auxiliaryLiftFirstHistory_stageChange_mem_expandedFootprint X _ (Or.inr (Or.inr rfl)) c hc hf hv hcv)

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The planar history's full expanded window, including every stage
-- change and every assigned face, projects to the cylindrical union.
theorem auxiliaryLiftFirst_exists_planarHistory_expandedUnion {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    let G := auxiliaryPeriodMap S
    ∃ (φ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory φ)
      (eBase : H.overlapGraph ≃g cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects),
      AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H ∧
      cylOrientedFace G '' interfaceExpandedFootprintFromData φ.spin (⋃ C, H.componentFootprint C)
        H.lower.intermediate.val H.lower.finalState.val H.interface.val =
      (auxiliaryLiftFirstExpandedFaces X : Set (CylOrientedFace G)) := by
  intro G
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S P root ht
  obtain ⟨H, trace, support, eBase, _, _, _, _, read⟩ :=
    auxiliaryLiftFirst_planarHistory_baseGraph_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  let L := X.history.lower
  let F := X.history.verticalDefects
  let π := quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂)
  let W := P.liftComponent root
  let A := ⋃ C, H.componentFootprint C
  let B := ⋃ C : AuxiliaryLiftFirstBaseComponent X, (cylLiftFirstInterfaceBaseFootprintComponents L F C).1
  have masks : AuxiliaryLiftFirstPlanarFaceReadout G W A B := by
    constructor
    · change cylOrientedFace G '' (⋃ C, H.componentFootprint C) =
        cylOrientedFace G '' (⋃ C : AuxiliaryLiftFirstBaseComponent X,
          (cylLiftFirstInterfaceBaseFootprintComponents L F C).1)
      simp only [Set.image_iUnion]
      rw [← eBase.connectedComponentEquiv.surjective.iUnion_comp
        (fun C : AuxiliaryLiftFirstBaseComponent X =>
          cylOrientedFace G '' (cylLiftFirstInterfaceBaseFootprintComponents L F C).1)]
      exact Set.iUnion_congr (fun C => (read C).1)
    · intro f hf v hv
      obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hf
      exact (read C).2 f hC v hv
  let V := projectedFootprintTriangleSupport A ∪
    projectCubeSet {c | H.lower.intermediate.val c ≠ φ.spin c} ∪
    projectCubeSet {c | H.lower.finalState.val c ≠ φ.spin c} ∪
    projectCubeSet {c | H.interface.val c ≠ φ.spin c}
  let V' := projectedFootprintTriangleSupport B ∪
    projectCubeSet {c | L.intermediate c ≠ auxiliaryReference S c} ∪
    projectCubeSet {c | L.finalSurface c ≠ auxiliaryReference S c} ∪
    projectCubeSet {c | X.history.interface c ≠ auxiliaryReference S c}
  have stageInside {σ τ : Cube → Bool}
      (hs : {c | τ c ≠ φ.spin c} = {c | IsWCube W c ∧ σ c ≠ auxiliaryReference S c}) :
      projectCubeSet {c | τ c ≠ φ.spin c} ⊆ W := by
    rw [hs]
    rintro v ⟨c, hc, hv⟩
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    exact hc.1 j
  have inside : V ⊆ W := by
    rintro v (((⟨f, hf, hv⟩ | hv) | hv) | hv)
    · exact masks.2 f hf v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)
    · exact stageInside support.1 hv
    · exact stageInside support.2.1 hv
    · exact stageInside support.2.2 hv
  have hproj : π '' V = π '' V' := by
    simp only [V, V', Set.image_union]
    rw [planarReadout_triangleImage masks,
      referenceChangeTriangleImage_of_planarStage X P hP root hW _ (Or.inl rfl) _ _ support.1,
      referenceChangeTriangleImage_of_planarStage X P hP root hW _ (Or.inr (Or.inl rfl)) _ _ support.2.1,
      referenceChangeTriangleImage_of_planarStage X P hP root hW _ (Or.inr (Or.inr rfl)) _ _ support.2.2]
  refine ⟨φ, H, eBase, support, ?_⟩
  change cylOrientedFace G '' interfaceReferenceTilingClosure φ.spin V = _
  rw [referenceTilingClosure_eq_of_planarAgreement P hM root φ (fun c hc => (trace c hc).1) V inside,
    referenceTilingClosure_orbit_eq_of_quotientImage V V' hproj]
  change cylOrientedFace G '' interfaceExpandedFootprintFromData (auxiliaryReference S) B
    L.intermediate L.finalSurface X.history.interface = _
  rw [← cylinderExpandedUnion_eq_expandedFootprintFromData X h₃, liftFirst_expandedFaces_coe X,
    Set.image_iUnion]

/-- A base component's cube changes are the changes of its three actual
owner families, each read relative to the reference of that step. -/
def auxiliaryLiftFirstPlanarBaseChange {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (C : H.overlapGraph.ConnectedComponent) (c : Cube) : Prop :=
  ∃ d : AuxiliaryLiftFirstPlanarOwner H, auxiliaryLiftFirstPlanarOwnerBaseComponent H d = C ∧
    auxiliaryLiftFirstPlanarOwnerChange H d c

/-- The actual planar base mask closed over its changed cubes (§3.3.6 [`sec:interface-perturbed-projected-history`]).
The union includes changes at the intermediate steps even when they cancel. -/
def auxiliaryLiftFirstPlanarExpandedComponent {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (C : H.overlapGraph.ConnectedComponent) :
    Set OrientedReferenceFace :=
  interfaceReferenceTilingClosure φ.spin
    (projectedFootprintTriangleSupport (H.componentFootprint C) ∪
      projectCubeSet {c | auxiliaryLiftFirstPlanarBaseChange H C c})

private theorem cylStageChange_iff_owner {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (h₃ : AuxiliarySectorVerticalActive S) (C : AuxiliaryLiftFirstBaseComponent X) (c : Cube) :
    auxiliaryLiftFirstRestrictedStageChange X C c ↔
      ∃ d : CylHistoryDefect X.history.lower ⊕ ↥X.history.verticalDefects,
        auxiliaryLiftFirstOwnerBaseComponent X d = C ∧ auxiliaryLiftFirstCylOwnerChange X d c := by
  have h := auxiliaryLiftFirstRestrictedStageChanges_iff_owner X h₃ C c
  dsimp only at h
  unfold auxiliaryLiftFirstRestrictedStageChange
  dsimp only
  rw [h]
  constructor
  · rintro (⟨d, hd, hc⟩ | ⟨d, hd, hc⟩ | ⟨d, hd, hc⟩)
    · exact ⟨.inl (.inl d), hd, hc⟩
    · exact ⟨.inl (.inr d), hd, hc⟩
    · exact ⟨.inr d, hd, hc⟩
  · rintro ⟨(d | d) | d, hd, hc⟩
    · exact Or.inl ⟨d, hd, hc⟩
    · exact Or.inr (Or.inl ⟨d, hd, hc⟩)
    · exact Or.inr (Or.inr ⟨d, hd, hc⟩)

private theorem planarOwnerChange_in_sheet {S : InterfaceMatchingSector} {φ : PlanarFootprintReference}
    {X : AuxiliaryInterfaceHistory S} {W : Set HexVertex} {H : InterfaceFinitePlanarHistory φ}
    (support : AuxiliaryLiftFirstPlanarHistorySupport X W H)
    (d : AuxiliaryLiftFirstPlanarOwner H) (c : Cube)
    (hc : auxiliaryLiftFirstPlanarOwnerChange H d c) :
    IsWCube W c := by
  have whole (σ : Cube → Bool) (s : Cube → Bool)
      (h : {x | σ x ≠ φ.spin x} = {x | IsWCube W x ∧ s x ≠ auxiliaryReference S x})
      (hc : σ c ≠ φ.spin c) : IsWCube W c := by
    have hm : c ∈ {x | σ x ≠ φ.spin x} := hc
    rw [h] at hm
    exact hm.1
  rcases d with (a | a) | a
  · have hp := H.lower.outerPatch.1 a.val a.property c
      (axisDefectSupport_of_spin_ne 0 _ _ c hc)
    exact whole _ _ support.1 (hp.trans_ne hc)
  · have hp := H.lower.innerPatch.1 a.val a.property c
      (axisDefectSupport_of_spin_ne 1 _ _ c hc)
    by_cases ht : H.lower.intermediate.val c = φ.spin c
    · exact whole _ _ support.2.1 (fun h => hc (hp.symm.trans (h.trans ht.symm)))
    · exact whole _ _ support.1 ht
  · have hp := H.patch.1 a.val a.property c (axisDefectSupport_of_spin_ne 2 _ _ c hc)
    by_cases hf : H.lower.finalState.val c = φ.spin c
    · exact whole _ _ support.2.2 (fun h => hc (hp.symm.trans (h.trans hf.symm)))
    · exact whole _ _ support.2.1 hf

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The lift preserves the expanded mask of each base component separately.
-- The same base graph isomorphism controls owner changes and assigns their masks.
theorem auxiliaryLiftFirst_planarHistory_expandedComponents_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    let G := auxiliaryPeriodMap S
    let W := P.liftComponent root
    ∃ (H : InterfaceFinitePlanarHistory φ)
      (eBase : H.overlapGraph ≃g cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects),
      AuxiliaryLiftFirstPlanarHistorySupport X W H ∧
      ∀ C, AuxiliaryLiftFirstPlanarFaceReadout G W (auxiliaryLiftFirstPlanarExpandedComponent H C)
        (cylLiftFirstInterfaceExpandedFootprint X.history (eBase.connectedComponentEquiv C)) := by
  intro G W
  obtain ⟨H, trace, support, eBase, eOwner, ownerBase, ownerChange, _, read⟩ :=
    auxiliaryLiftFirst_planarHistory_baseGraph_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  refine ⟨H, eBase, support, ?_⟩
  intro C
  let D := eBase.connectedComponentEquiv C
  let A := H.componentFootprint C
  let B := (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects D).1
  let V := projectedFootprintTriangleSupport A ∪ projectCubeSet {c | auxiliaryLiftFirstPlanarBaseChange H C c}
  let V' := projectedFootprintTriangleSupport B ∪ projectCubeSet {c | auxiliaryLiftFirstRestrictedStageChange X D c}
  let π := quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂)
  have supported (c : Cube) (hc : auxiliaryLiftFirstPlanarBaseChange H C c) : IsWCube W c := by
    obtain ⟨d, _, hd⟩ := hc
    exact planarOwnerChange_in_sheet support d c hd
  have changeTrace (c : Cube) (hc : IsWCube W c) :
      auxiliaryLiftFirstPlanarBaseChange H C c ↔ auxiliaryLiftFirstRestrictedStageChange X D c := by
    rw [cylStageChange_iff_owner X h₃ D c]
    constructor
    · rintro ⟨d, hd, he⟩
      exact ⟨eOwner d, (ownerBase d).symm.trans (congrArg eBase.connectedComponentEquiv hd),
        (ownerChange d c ⟨0, hc 0⟩).mp he⟩
    · rintro ⟨d, hd, he⟩
      obtain ⟨a, rfl⟩ := eOwner.surjective d
      exact ⟨a, eBase.connectedComponentEquiv.injective ((ownerBase a).trans hd),
        (ownerChange a c ⟨0, hc 0⟩).mpr he⟩
  have inside : V ⊆ W := by
    rintro v (⟨f, hf, hv⟩ | ⟨c, hc, hv⟩)
    · exact (read C).2 f hf v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)
    · obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
      exact supported c hc j
  have place (c : Cube) (hc : auxiliaryLiftFirstRestrictedStageChange X D c) :
      ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂, IsWCube W (c + G p) := by
    rcases liftFirst_restrictedChange_imp_anyStage X h₃ D c hc with h | h | h
    · exact liftFirst_stageChange_lifts X P hP root hW _ (Or.inl rfl) c h
    · exact liftFirst_stageChange_lifts X P hP root hW _ (Or.inr (Or.inl rfl)) c h
    · exact liftFirst_stageChange_lifts X P hP root hW _ (Or.inr (Or.inr rfl)) c h
  have projection :
      π '' projectCubeSet {c | auxiliaryLiftFirstPlanarBaseChange H C c} =
        π '' projectCubeSet {c | auxiliaryLiftFirstRestrictedStageChange X D c} := by
    ext q
    constructor
    · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
      exact ⟨v, ⟨c, (changeTrace c (supported c hc)).mp hc, hv⟩, rfl⟩
    · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
      obtain ⟨p, hp⟩ := place c hc
      obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
      have hd := (liftFirst_restrictedChange_shift_iff X h₃ D c p).mpr hc
      exact ⟨hexTri (c + G p) j, ⟨c + G p, (changeTrace _ hp).mpr hd, hexTri_mem_projection _ j⟩, by
        change quotientHex _ (hexTri (c + auxiliaryPeriodMap S p) j) = _
        rw [hexTri_translate, diagProj_matchingPeriodHom, quotientHex_translate_period p.property]⟩
  have hproj : π '' V = π '' V' := by
    simp only [V, V', Set.image_union]
    rw [planarReadout_triangleImage (read C), projection]
  refine ⟨?_, ?_⟩
  · change cylOrientedFace G '' interfaceReferenceTilingClosure φ.spin V = _
    rw [referenceTilingClosure_eq_of_planarAgreement P hM root φ (fun c hc => (trace c hc).1) V inside,
      referenceTilingClosure_orbit_eq_of_quotientImage V V' hproj, auxiliaryLiftFirstExpandedFootprint_eq X D]
  · intro f hf v hv
    have h : f ∈ interfaceReferenceTilingClosure (auxiliaryReference S) V := by
      rw [← referenceTilingClosure_eq_of_planarAgreement P hM root φ (fun c hc => (trace c hc).1) V inside]
      exact hf
    obtain ⟨hr, w, hwf, hw⟩ := h
    exact referenceFace_in_sheet P hM root hr hwf (inside hw) v hv

end TiltedIsing.Impl.RG
