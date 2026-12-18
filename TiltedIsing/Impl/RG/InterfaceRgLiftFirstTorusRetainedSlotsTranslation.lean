-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusHistoryTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowCover
import TiltedIsing.Impl.Interface.InterfaceTranslateFootprint
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.RG.CanonicalReferenceTranslation

/-! # Translation of the retained owners of actual lift-first histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
local notation "Λ" => diagonalLattice n a b

private theorem translatedOrbitMask {A : Type} [AddCommGroup A] {P Q : A →+ Cube}
    (hp : P = Q) (u : Cube) {F F' : Set OrientedReferenceFace}
    (hF : ∀ q, orientedFaceShift u q ∈ F' ↔ q ∈ F)
    (q : CylOrientedFace P) :
    auxiliaryLiftFirst_cylFaceTranslation hp u q ∈ cylOrientedFace Q '' F' ↔
      q ∈ cylOrientedFace P '' F := by
  let E := auxiliaryLiftFirst_cylFaceTranslation hp u
  constructor
  · rintro ⟨p, hp', hq⟩
    obtain ⟨r, rfl⟩ := (orientedFaceShift u).surjective p
    exact ⟨r, (hF r).mp hp', E.injective
      ((auxiliaryLiftFirst_cylFaceTranslation_mk hp u r).trans hq)⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨orientedFaceShift u r, (hF r).mpr hr,
      (auxiliaryLiftFirst_cylFaceTranslation_mk hp u r).symm⟩

/-- Every original owner of an actual auxiliary history has the corresponding owner
in the translated history. Its entire retained physical-face mask translates. -/
theorem auxiliaryLiftFirst_actualRetainedOwners_translate
    {M N : HoneycombTorusMatching Λ} (u : Cube)
    (hp : auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn M) =
      auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn N))
    (href : physicalInterfaceCubeTranslate u (auxiliaryReference (interfaceMatchingSectorOf n a b hn M)) =
      auxiliaryReference (interfaceMatchingSectorOf n a b hn N))
    (X : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n a b hn M))
    (Y : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n a b hn N))
    (hmid : Y.history.lower.intermediate = physicalInterfaceCubeTranslate u X.history.lower.intermediate)
    (hfin : Y.history.lower.finalSurface = physicalInterfaceCubeTranslate u X.history.lower.finalSurface)
    (hI : Y.history.interface = physicalInterfaceCubeTranslate u X.history.interface) :
    ∃ E : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y,
      (∀ (d : CylHistoryOuterDefect X.history.lower), ∃ d', E (.inl (.inl d)) = .inl (.inl d')) ∧
      (∀ (d : CylHistoryInnerDefect X.history.lower), ∃ d', E (.inl (.inr d)) = .inl (.inr d')) ∧
      (∀ (d : ↥X.history.verticalDefects), ∃ d', E (.inr d) = .inr d') ∧
      ∀ d q, auxiliaryLiftFirst_cylFaceTranslation hp u q ∈ auxiliaryLiftFirstRetainedOwnerFaces Y (E d) ↔
        q ∈ auxiliaryLiftFirstRetainedOwnerFaces X d := by
  let S := interfaceMatchingSectorOf n a b hn M
  let S' := interfaceMatchingSectorOf n a b hn N
  let P := auxiliaryPeriodMap S
  let Q := auxiliaryPeriodMap S'
  let H := X.history.lower
  let H' := Y.history.lower
  have hout : ∀ d ∈ H.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration) := by
    by_cases h : lozengeCount n a b M 0 = 0
    · rw [(auxiliaryHistory_inactiveDefects X).1 h]
      simp
    · exact (X.outerStep.2 h).2
  have hin : ∀ d ∈ H.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
    by_cases h : lozengeCount n a b M 1 = 0
    · rw [(auxiliaryHistory_inactiveDefects X).2 h]
      simp
    · exact (X.innerStep.2 h).2.2
  obtain ⟨E₀, h₀⟩ := auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch P 0 u hp href
    H.outerDefects H'.outerDefects H.outerSeparated H'.outerSeparated
    H.outerSupportsNonempty H'.outerSupportsNonempty hout
    (H'.intermediateIsPatch.symm.trans
      (hmid.trans (congrArg (physicalInterfaceCubeTranslate u) H.intermediateIsPatch)))
  obtain ⟨E₁, h₁⟩ := auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch P 1 u hp hmid.symm
    H.innerDefects H'.innerDefects H.innerSeparated H'.innerSeparated
    H.innerSupportsNonempty H'.innerSupportsNonempty hin
    (H'.finalIsPatch.symm.trans
      (hfin.trans (congrArg (physicalInterfaceCubeTranslate u) H.finalIsPatch)))
  obtain ⟨E₂, h₂⟩ := auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch P 2 u hp hfin.symm
    X.history.verticalDefects Y.history.verticalDefects X.history.verticalSeparated Y.history.verticalSeparated
    X.history.verticalNonempty Y.history.verticalNonempty (fun d _ => d.periodicBubbleFree.2)
    (Y.history.interfaceIsPatch.symm.trans
      (hI.trans (congrArg (physicalInterfaceCubeTranslate u) X.history.interfaceIsPatch)))
  let E : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y := (E₀.sumCongr E₁).sumCongr E₂
  have faces (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈ orientedReferenceFaces (auxiliaryReference S') ↔
        q ∈ orientedReferenceFaces (auxiliaryReference S) := by
    rw [← href, mem_orientedReferenceFaces_interfaceTranslate]
    convert Iff.rfl using 2
    rcases q with ⟨⟨c, j⟩, b⟩
    simp [orientedFaceShift]
  have orbit (q : CylOrientedFace P) :
      auxiliaryLiftFirst_cylFaceTranslation hp u q ∈ cylOrientedFace Q '' orientedReferenceFaces (auxiliaryReference S') ↔
        q ∈ cylOrientedFace P '' orientedReferenceFaces (auxiliaryReference S) :=
    translatedOrbitMask hp u faces q
  refine ⟨E, fun d => ⟨E₀ d, rfl⟩, fun d => ⟨E₁ d, rfl⟩, fun d => ⟨E₂ d, rfl⟩, ?_⟩
  intro d q
  simp only [auxiliaryLiftFirstRetainedOwnerFaces, Set.mem_inter_iff]
  refine and_congr ?_ (orbit q)
  have same (i : Fin 3) (σ τ : Cube → Bool) (h : σ = τ)
      (D : Set (CylAxisSquareTorus Q i)) (p : OrientedReferenceFace) :
      p ∈ cylLiftFirstFaces Q i σ D ↔ p ∈ cylLiftFirstFaces Q i τ D := by
    subst τ
    rfl
  rcases d with (d | d) | d
  · exact translatedOrbitMask hp u (fun p => by
      change orientedFaceShift u p ∈ cylLiftFirstFaces Q 0 (auxiliaryReference S') (E₀ d).val.support ↔
        p ∈ cylLiftFirstFaces P 0 (auxiliaryReference S) d.val.support
      have he : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' := href
      exact (same 0 _ _ he.symm (E₀ d).val.support _).trans ((h₀ d).2 (auxiliaryReference S) p)) q
  · exact translatedOrbitMask hp u (fun p => by
      change orientedFaceShift u p ∈ cylLiftFirstFaces Q 1 H'.intermediate (E₁ d).val.support ↔
        p ∈ cylLiftFirstFaces P 1 H.intermediate d.val.support
      have he : H'.intermediate = physicalInterfaceCubeTranslate u H.intermediate := hmid
      exact (same 1 _ _ he (E₁ d).val.support _).trans ((h₁ d).2 H.intermediate p)) q
  · exact translatedOrbitMask hp u (fun p => by
      change orientedFaceShift u p ∈ cylLiftFirstFaces Q 2 (auxiliaryReference S') (E₂ d).val.support ↔
        p ∈ cylLiftFirstFaces P 2 (auxiliaryReference S) d.val.support
      have he : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' := href
      exact (same 2 _ _ he.symm (E₂ d).val.support _).trans ((h₂ d).2 (auxiliaryReference S) p)) q

private theorem verticalFaceIndex_shift {A : Type} [AddCommGroup A] (P : A →+ Cube)
    (u : Cube) (q r : OrientedReferenceFace) :
    cylVerticalFaceIndex (cylOrientedFace P (orientedFaceShift u q)) =
      cylVerticalFaceIndex (cylOrientedFace P (orientedFaceShift u r)) ↔
      cylVerticalFaceIndex (cylOrientedFace P q) = cylVerticalFaceIndex (cylOrientedFace P r) := by
  rw [cylVerticalFaceIndex_mk, cylVerticalFaceIndex_mk, cylVerticalFaceIndex_mk, cylVerticalFaceIndex_mk]
  change ((QuotientAddGroup.mk (axisProjection 2 (q.1.1 + u)) : CylAxisSquareTorus P 2), q.1.2) =
    (QuotientAddGroup.mk (axisProjection 2 (r.1.1 + u)), r.1.2) ↔ _
  simp only [map_add, QuotientAddGroup.mk_add, Prod.mk.injEq, add_left_inj]
  rfl

private theorem rotatedFaceIndex_shift {A : Type} [AddCommGroup A] (P : A →+ Cube)
    (i : Fin 3) (u : Cube) (q r : OrientedReferenceFace) :
    cylVerticalFaceIndex (cylRotOrbitEquiv P i (cylOrientedFace P (orientedFaceShift u q))) =
      cylVerticalFaceIndex (cylRotOrbitEquiv P i (cylOrientedFace P (orientedFaceShift u r))) ↔
    cylVerticalFaceIndex (cylRotOrbitEquiv P i (cylOrientedFace P q)) =
      cylVerticalFaceIndex (cylRotOrbitEquiv P i (cylOrientedFace P r)) := by
  let rot (f : OrientedReferenceFace) : OrientedReferenceFace :=
    ((axisRotateCube i f.1.1, axisRotateDirection i f.1.2), f.2)
  have hrot (f : OrientedReferenceFace) :
      rot (orientedFaceShift u f) = orientedFaceShift (axisRotateCube i u) (rot f) := by
    rcases f with ⟨⟨c, j⟩, b⟩
    fin_cases i <;> rfl
  change cylVerticalFaceIndex (cylOrientedFace (cylRot i P) (rot (orientedFaceShift u q))) =
    cylVerticalFaceIndex (cylOrientedFace (cylRot i P) (rot (orientedFaceShift u r))) ↔ _
  rw [hrot, hrot]
  exact verticalFaceIndex_shift (cylRot i P) (axisRotateCube i u) (rot q) (rot r)

private theorem longSlices_equiv_of_slotTransport {A B I J : Type} (E : A ≃ B)
    (F : Set A) (F' : Set B) (hF : ∀ q, E q ∈ F' ↔ q ∈ F)
    (s : A → I) (s' : B → J) (hslot : ∀ q r, s' (E q) = s' (E r) ↔ s q = s r)
    (L : ℕ) (hL : 0 < L) :
    let V (j : I) := {q ∈ F | s q = j}
    let V' (j : J) := {q ∈ F' | s' q = j}
    ∃ S : {j : I // L ≤ (V j).ncard} ≃ {j : J // L ≤ (V' j).ncard},
      ∀ j, V' (S j).val = E '' V j.val := by
  intro V V'
  have hread (q : A) : V' (s' (E q)) = E '' V (s q) := by
    ext r
    obtain ⟨p, rfl⟩ := E.surjective r
    have himage : E p ∈ E '' V (s q) ↔ p ∈ V (s q) := E.injective.mem_set_image
    exact (and_congr (hF p) (hslot p q)).trans himage.symm
  have hcard (q : A) : (V' (s' (E q))).ncard = (V (s q)).ncard := by
    rw [hread]
    exact E.injective.injOn.ncard_image
  have nonemptyOfPos {Z : Type} {V : Set Z} (h : 0 < V.ncard) : V.Nonempty :=
    (Set.ncard_pos (Set.finite_of_ncard_pos h)).mp h
  let rep (j : {j : I // L ≤ (V j).ncard}) : A :=
    ((nonemptyOfPos (hL.trans_le j.property))).choose
  have hrep (j : {j : I // L ≤ (V j).ncard}) : s (rep j) = j.val :=
    ((nonemptyOfPos (hL.trans_le j.property))).choose_spec.2
  let f (j : {j : I // L ≤ (V j).ncard}) : {j : J // L ≤ (V' j).ncard} :=
    ⟨s' (E (rep j)), by rw [hcard, hrep]; exact j.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← hrep a, ← hrep b]
    exact (hslot _ _).mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨q, hq⟩ := nonemptyOfPos (hL.trans_le j.property)
    obtain ⟨p, rfl⟩ := E.surjective q
    have hj : s' (E p) = j.val := hq.2
    let k : {k : I // L ≤ (V k).ncard} :=
      ⟨s p, by rw [← hcard, hj]; exact j.property⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact ((hslot (rep k) p).mpr (hrep k)).trans hj
  refine ⟨Equiv.ofBijective f ⟨hf, hsurj⟩, fun j => ?_⟩
  change V' (s' (E (rep j))) = E '' V j.val
  rw [hread, hrep]

-- Statement (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On an actual translated history, reindex every retained long row slot
-- with all of its original oriented face incidences.
theorem auxiliaryLiftFirst_torusHistoryLongSlots_translate (t : HexCoord)
    (M : HoneycombTorusMatching Λ) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      ∃ hp : auxiliaryPeriodMap S = auxiliaryPeriodMap S',
      physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ H : AuxiliaryInterfaceHistory S ≃ AuxiliaryInterfaceHistory S',
        (∀ X, (H X).history.interface = physicalInterfaceCubeTranslate u X.history.interface) ∧
        ∀ X (L : ℕ), 0 < L →
          ∃ E : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner (H X),
            ∀ d, ∃ R : {j : AuxiliaryOldOwnerSlot X d // L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard} ≃
                {j : AuxiliaryOldOwnerSlot (H X) (E d) // L ≤ (auxiliaryLiftFirstRetainedSlot (H X) (E d) j).ncard},
              ∀ j, auxiliaryLiftFirstRetainedSlot (H X) (E d) (R j).val =
                auxiliaryLiftFirst_cylFaceTranslation hp u '' auxiliaryLiftFirstRetainedSlot X d j.val := by
  intro N S S'
  obtain ⟨u, hu, hp, href, H, hH⟩ := auxiliaryLiftFirst_torusHistory_translate hn t M
  refine ⟨u, hu, hp, href, H, fun X => (hH X).2.2.1, ?_⟩
  intro X L hL
  let Y := H X
  obtain ⟨E, h₀, h₁, h₂, hmask⟩ := auxiliaryLiftFirst_actualRetainedOwners_translate hn u hp href X Y
    (hH X).1 (hH X).2.1 (hH X).2.2.1
  refine ⟨E, fun d => longSlices_equiv_of_slotTransport (auxiliaryLiftFirst_cylFaceTranslation hp u)
    (auxiliaryLiftFirstRetainedOwnerFaces X d) (auxiliaryLiftFirstRetainedOwnerFaces Y (E d))
    (hmask d) (auxiliaryOldOwnerSlot X d) (auxiliaryOldOwnerSlot Y (E d)) ?_ L hL⟩
  intro q r
  obtain ⟨⟨c, i⟩, b⟩ := q
  obtain ⟨⟨c', i'⟩, b'⟩ := r
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective c'
  let f : OrientedReferenceFace := ((z, i), b)
  let g : OrientedReferenceFace := ((z', i'), b')
  change auxiliaryOldOwnerSlot Y (E d) (auxiliaryLiftFirst_cylFaceTranslation hp u (cylOrientedFace _ f)) =
      auxiliaryOldOwnerSlot Y (E d) (auxiliaryLiftFirst_cylFaceTranslation hp u (cylOrientedFace _ g)) ↔
    auxiliaryOldOwnerSlot X d (cylOrientedFace _ f) = auxiliaryOldOwnerSlot X d (cylOrientedFace _ g)
  rw [auxiliaryLiftFirst_cylFaceTranslation_mk hp u f, auxiliaryLiftFirst_cylFaceTranslation_mk hp u g]
  have rotEq {A : Type} [AddCommGroup A] {P Q : A →+ Cube} (h : P = Q) (i : Fin 3) :
      cylVerticalFaceIndex (cylRotOrbitEquiv Q i (cylOrientedFace Q (orientedFaceShift u f))) =
        cylVerticalFaceIndex (cylRotOrbitEquiv Q i (cylOrientedFace Q (orientedFaceShift u g))) ↔
      cylVerticalFaceIndex (cylRotOrbitEquiv P i (cylOrientedFace P f)) =
        cylVerticalFaceIndex (cylRotOrbitEquiv P i (cylOrientedFace P g)) := by
    subst Q
    exact rotatedFaceIndex_shift P i u f g
  have vertEq {A : Type} [AddCommGroup A] {P Q : A →+ Cube} (h : P = Q) :
      cylVerticalFaceIndex (cylOrientedFace Q (orientedFaceShift u f)) =
        cylVerticalFaceIndex (cylOrientedFace Q (orientedFaceShift u g)) ↔
      cylVerticalFaceIndex (cylOrientedFace P f) = cylVerticalFaceIndex (cylOrientedFace P g) := by
    subst Q
    exact verticalFaceIndex_shift P u f g
  rcases d with (d | d) | d
  · obtain ⟨d', he⟩ := h₀ d
    rw [he]
    exact rotEq hp 0
  · obtain ⟨d', he⟩ := h₁ d
    rw [he]
    exact rotEq hp 1
  · obtain ⟨d', he⟩ := h₂ d
    rw [he]
    exact vertEq hp

/-- Read the exact tile set of a retained orbit slice through all planar representatives. -/
def auxiliaryLiftFirstSlotTileImage (S : InterfaceMatchingSector)
    (V : Set (CylOrientedFace (auxiliaryPeriodMap S))) : Set (PeriodicTile S.n S.Θ₁ S.Θ₂) :=
  (fun q : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge q.1.1 q.1.2)) ''
    (cylOrientedFace (auxiliaryPeriodMap S) ⁻¹' V)

/-- At the actual translated torus reference, long slots carry precisely the translated
tile sets of their retained orbits, with no restriction on winding. -/
theorem auxiliaryLiftFirst_torusHistoryLongSlotTiles_translate (t : HexCoord)
    (M : HoneycombTorusMatching Λ) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ H : AuxiliaryInterfaceHistory S ≃ AuxiliaryInterfaceHistory S',
        (∀ X, (H X).history.interface = physicalInterfaceCubeTranslate u X.history.interface) ∧
        ∀ X (L : ℕ), 0 < L →
          ∃ E : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner (H X),
            ∀ d, ∃ R : {j : AuxiliaryOldOwnerSlot X d // L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard} ≃
                {j : AuxiliaryOldOwnerSlot (H X) (E d) // L ≤ (auxiliaryLiftFirstRetainedSlot (H X) (E d) j).ncard},
              ∀ j, auxiliaryLiftFirstSlotTileImage S' (auxiliaryLiftFirstRetainedSlot (H X) (E d) (R j).val) =
                canonicalTileTranslation n a b t '' auxiliaryLiftFirstSlotTileImage S
                  (auxiliaryLiftFirstRetainedSlot X d j.val) := by
  intro N S S'
  obtain ⟨u, hu, hp, href, H, hI, hs⟩ := auxiliaryLiftFirst_torusHistoryLongSlots_translate hn t M
  refine ⟨u, hu, href, H, hI, fun X L hL => ?_⟩
  obtain ⟨E, hE⟩ := hs X L hL
  refine ⟨E, fun d => ?_⟩
  obtain ⟨R, hR⟩ := hE d
  refine ⟨R, fun j => ?_⟩
  let V := auxiliaryLiftFirstRetainedSlot X d j.val
  let V' := auxiliaryLiftFirstRetainedSlot (H X) (E d) (R j).val
  let e := auxiliaryLiftFirst_cylFaceTranslation hp u
  have orbit (q : OrientedReferenceFace) :
      cylOrientedFace (auxiliaryPeriodMap S') (orientedFaceShift u q) ∈ V' ↔
        cylOrientedFace (auxiliaryPeriodMap S) q ∈ V := by
    have hV : V' = e '' V := hR j
    have hm : e (cylOrientedFace (auxiliaryPeriodMap S) q) =
        cylOrientedFace (auxiliaryPeriodMap S') (orientedFaceShift u q) :=
      auxiliaryLiftFirst_cylFaceTranslation_mk hp u q
    rw [hV, ← hm]
    exact e.injective.mem_set_image
  have tile (q : OrientedReferenceFace) :
      projectPeriodicTile n a b (plaquetteEdge (orientedFaceShift u q).1.1 (orientedFaceShift u q).1.2) =
        canonicalTileTranslation n a b t (projectPeriodicTile n a b (plaquetteEdge q.1.1 q.1.2)) := by
    change projectPeriodicTile n a b (plaquetteEdge (q.1.1 + u) q.1.2) = _
    rw [plaquetteEdge_translate, hu]
    exact physicalProjection_translate t _
  change auxiliaryLiftFirstSlotTileImage S' V' = canonicalTileTranslation n a b t '' auxiliaryLiftFirstSlotTileImage S V
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨r, rfl⟩ := (orientedFaceShift u).surjective q
    exact ⟨_, ⟨r, (orbit r).mp hq, rfl⟩, (tile r).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨orientedFaceShift u q, (orbit q).mpr hq, tile q⟩

end
end TiltedIsing.Impl.RG
