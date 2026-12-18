-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstCylHistoryTranslation
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryComponents
import TiltedIsing.Impl.Interface.InterfaceTranslateFootprint
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintGraph
import TiltedIsing.Impl.Interface.InterfaceTranslateExpanded

/-! # Spatial translation of the lower and base lift-first overlap graphs -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P Q : Λ →+ Cube} {φ ψ : Cube → Bool}
  {hφ : IsMonotoneSurface φ} {hψ : IsMonotoneSurface ψ} (u : Cube)

private theorem orientedReferenceFaces_shift_mem (σ : Cube → Bool) (q : OrientedReferenceFace) :
    orientedFaceShift u q ∈ orientedReferenceFaces (physicalInterfaceCubeTranslate u σ) ↔
      q ∈ orientedReferenceFaces σ := by
  rw [mem_orientedReferenceFaces_interfaceTranslate]
  obtain ⟨⟨c, j⟩, b⟩ := q
  simp [orientedFaceShift]

private theorem overlaps_shift_iff {A B A' B' : Set OrientedReferenceFace}
    (ha : ∀ q, orientedFaceShift u q ∈ A' ↔ q ∈ A)
    (hb : ∀ q, orientedFaceShift u q ∈ B' ↔ q ∈ B) :
    (A' ∩ B').Nonempty ↔ (A ∩ B).Nonempty := by
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨q, rfl⟩ := (orientedFaceShift u).surjective q'
    exact ⟨q, (ha q).mp hq'.1, (hb q).mp hq'.2⟩
  · rintro ⟨q, hq⟩
    exact ⟨orientedFaceShift u q, (ha q).mpr hq.1, (hb q).mpr hq.2⟩

/-- Translation preserves the actual lower overlap graph and every lower component footprint. -/
theorem auxiliaryLiftFirst_lowerGraphIso_of_translation
    (hP : P = Q) (hψ' : physicalInterfaceCubeTranslate u φ = ψ)
    (X : CylTwoStepHistory P φ hφ) (Y : CylTwoStepHistory Q ψ hψ)
    (hmid : Y.intermediate = physicalInterfaceCubeTranslate u X.intermediate)
    (hfin : Y.finalSurface = physicalInterfaceCubeTranslate u X.finalSurface)
    (hout : ∀ d ∈ X.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration))
    (hin : ∀ d ∈ X.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration)) :
    ∃ G : cylLiftFirstHistoryOverlapGraph X ≃g cylLiftFirstHistoryOverlapGraph Y,
      (∀ C q, orientedFaceShift u q ∈
        cylLiftFirstHistoryFootprint Y (G.connectedComponentEquiv C) ↔
        q ∈ cylLiftFirstHistoryFootprint X C) ∧
      ∃ (E₀ : CylHistoryOuterDefect X ≃ CylHistoryOuterDefect Y)
        (E₁ : CylHistoryInnerDefect X ≃ CylHistoryInnerDefect Y),
        (∀ a, G (Sum.inl a) = Sum.inl (E₀ a) ∧
          (E₀ a).val.configuration = physicalInterfaceCubeTranslate u a.val.configuration) ∧
        (∀ g, G (Sum.inr g) = Sum.inr (E₁ g) ∧
          (E₁ g).val.configuration = physicalInterfaceCubeTranslate u g.val.configuration) := by
  obtain ⟨E₀, hE₀⟩ := auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch P 0 u hP hψ'
    X.outerDefects Y.outerDefects X.outerSeparated Y.outerSeparated
    X.outerSupportsNonempty Y.outerSupportsNonempty hout
    (Y.intermediateIsPatch.symm.trans
      (hmid.trans (congrArg (physicalInterfaceCubeTranslate u) X.intermediateIsPatch)))
  obtain ⟨E₁, hE₁⟩ := auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch P 1 u hP hmid.symm
    X.innerDefects Y.innerDefects X.innerSeparated Y.innerSeparated
    X.innerSupportsNonempty Y.innerSupportsNonempty hin
    (Y.finalIsPatch.symm.trans
      (hfin.trans (congrArg (physicalInterfaceCubeTranslate u) X.finalIsPatch)))
  have outer (a : CylHistoryOuterDefect X) (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈ cylLiftFirstHistoryOuterFootprint Y (E₀ a) ↔
        q ∈ cylLiftFirstHistoryOuterFootprint X a := by
    unfold cylLiftFirstHistoryOuterFootprint
    simpa only [hψ'] using (hE₀ a).2 φ q
  have inner (a : CylHistoryInnerDefect X) (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈ cylLiftFirstHistoryInnerFootprint Y (E₁ a) ↔
        q ∈ cylLiftFirstHistoryInnerFootprint X a := by
    unfold cylLiftFirstHistoryInnerFootprint
    simpa only [← hmid] using (hE₁ a).2 X.intermediate q
  have carrier (q r : OrientedReferenceFace) :
      orientedFaceShift u r ∈ cylLiftFirstHistoryFaceCarrier Y (orientedFaceShift u q) ↔
        r ∈ cylLiftFirstHistoryFaceCarrier X q := by
    unfold cylLiftFirstHistoryFaceCarrier
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine or_congr ?_ ?_
    · rw [hmid, ← hψ', orientedReferenceFaces_shift_mem, orientedReferenceFaces_shift_mem]
      exact and_congr (orientedFaceShift u).injective.eq_iff Iff.rfl
    · have added (a : CylHistoryOuterDefect X) :
          orientedFaceShift u q ∈ cylAxisDefectAddedFaces (E₀ a).val ↔
            q ∈ cylAxisDefectAddedFaces a.val := by
        unfold cylAxisDefectAddedFaces
        simp only [Set.mem_sdiff, (hE₀ a).1, ← hψ', orientedReferenceFaces_shift_mem]
      constructor
      · rintro ⟨a', ha', hr'⟩
        obtain ⟨a, rfl⟩ := E₀.surjective a'
        exact ⟨a, (added a).mp ha', (outer a r).mp hr'⟩
      · rintro ⟨a, ha, hr⟩
        exact ⟨E₀ a, (added a).mpr ha, (outer a r).mpr hr⟩
  have carried (g : CylHistoryInnerDefect X) (r : OrientedReferenceFace) :
      orientedFaceShift u r ∈ cylLiftFirstHistoryCarriedFootprint Y (E₁ g) ↔
        r ∈ cylLiftFirstHistoryCarriedFootprint X g := by
    simp only [cylLiftFirstHistoryCarriedFootprint, Set.mem_iUnion]
    constructor
    · rintro ⟨q', hq', hr'⟩
      obtain ⟨q, rfl⟩ := (orientedFaceShift u).surjective q'
      exact ⟨q, (inner g q).mp hq', (carrier q r).mp hr'⟩
    · rintro ⟨q, hq, hr⟩
      exact ⟨orientedFaceShift u q, (inner g q).mpr hq, (carrier q r).mpr hr⟩
  let E : CylHistoryDefect X ≃ CylHistoryDefect Y := Equiv.sumCongr E₀ E₁
  have assigned (d : CylHistoryDefect X) (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈ cylLiftFirstHistoryAssignedFootprint Y (E d) ↔
        q ∈ cylLiftFirstHistoryAssignedFootprint X d := by
    cases d with
    | inl a => exact outer a q
    | inr g => exact carried g q
  let G : cylLiftFirstHistoryOverlapGraph X ≃g cylLiftFirstHistoryOverlapGraph Y :=
    ⟨E, fun {a b} => and_congr E.injective.ne_iff
      (overlaps_shift_iff u (assigned a) (assigned b))⟩
  refine ⟨G, ?_, E₀, E₁, fun a => ⟨rfl, (hE₀ a).1⟩, fun g => ⟨rfl, (hE₁ g).1⟩⟩
  intro C q
  simp only [cylLiftFirstHistoryFootprint, Set.mem_iUnion]
  constructor
  · rintro ⟨d', hd', hq'⟩
    obtain ⟨d, rfl⟩ := E.surjective d'
    exact ⟨d, (mem_supp_iso_iff G C d).mp hd', (assigned d q).mp hq'⟩
  · rintro ⟨d, hd, hq⟩
    exact ⟨E d, (mem_supp_iso_iff G C d).mpr hd, (assigned d q).mpr hq⟩

private theorem restrictedPatch_translation {i : Fin 3} {σ τ : Cube → Bool}
    (hτ : τ = physicalInterfaceCubeTranslate u σ)
    {F : Finset (CylAxisDefect P i σ)} {F' : Finset (CylAxisDefect Q i τ)}
    (e : ↥F ≃ ↥F')
    (hc : ∀ a : ↥F, (e a).val.configuration = physicalInterfaceCubeTranslate u a.val.configuration)
    {R : Finset (CylAxisDefect P i σ)} {R' : Finset (CylAxisDefect Q i τ)}
    (hr : R ⊆ F) (hr' : R' ⊆ F')
    (hm : ∀ a : ↥F, (e a).val ∈ R' ↔ a.val ∈ R)
    (hs : CylAxisDefectFamilySeparated R) (hs' : CylAxisDefectFamilySeparated R')
    (ρ : Cube → Bool) :
    rebaseCylAxisDefectPatch R' hs' (physicalInterfaceCubeTranslate u ρ) =
      physicalInterfaceCubeTranslate u (rebaseCylAxisDefectPatch R hs ρ) := by
  funext c
  let k := c - u
  have read (a : ↥F) :
      axisPlanePoint i c ∈ cylAxisSupportLift Q i (e a).val.support ↔
        axisPlanePoint i k ∈ cylAxisSupportLift P i a.val.support := by
    rw [← (e a).val.supportLiftEq, ← a.val.supportLiftEq, hc a, hτ,
      mem_axisDefectSupport_interfaceTranslate]
    rw [show axisPlanePoint i k = axisPlanePoint i c - axisPlanePoint i u from
      map_sub (axisProjection i) c u]
  change rebaseCylAxisDefectPatch R' hs' (physicalInterfaceCubeTranslate u ρ) c =
    rebaseCylAxisDefectPatch R hs ρ k
  unfold rebaseCylAxisDefectPatch
  by_cases h : ∃ d ∈ R, axisPlanePoint i k ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hsupport⟩ := h
    let a : ↥F := ⟨d, hr hd⟩
    have hd' := (hm a).mpr hd
    have hsupport' := (read a).mpr hsupport
    rw [ite_eq_left ⟨(e a).val, hd', hsupport'⟩, ite_eq_left ⟨d, hd, hsupport⟩,
      combineCylAxisDefectFamily_eq_on_support _ hs' _ hd' c hsupport',
      combineCylAxisDefectFamily_eq_on_support _ hs _ hd k hsupport, hc a]
    rfl
  · have h' : ¬ ∃ d ∈ R', axisPlanePoint i c ∈ cylAxisSupportLift Q i d.support := by
      rintro ⟨d', hd', hd'c⟩
      let a := e.symm ⟨d', hr' hd'⟩
      have ha : e a = ⟨d', hr' hd'⟩ := e.apply_symm_apply _
      apply h
      refine ⟨a.val, (hm a).mp ?_, (read a).mp ?_⟩
      · rw [ha]; exact hd'
      · rw [ha]; exact hd'c
    rw [ite_eq_right h', ite_eq_right h]
    rfl

private theorem rebasePatch_on_reference {P : Λ →+ Cube} {i : Fin 3} {σ : Cube → Bool}
    (R : Finset (CylAxisDefect P i σ)) (hs : CylAxisDefectFamilySeparated R) :
    rebaseCylAxisDefectPatch R hs σ = combineCylAxisDefectFamily P i σ R hs := by
  funext c
  unfold rebaseCylAxisDefectPatch
  split
  · rfl
  · rename_i h
    exact (combineCylAxisDefectFamily_eq_off_support R hs c
      (fun d hd hc => h ⟨d, hd, hc⟩)).symm

private theorem filter_subtype_membership {α : Type} (F : Finset α) (p : ↥F → Prop) (a : ↥F) :
    a.val ∈ F.filter (fun d => ∃ hd : d ∈ F, p ⟨d, hd⟩) ↔ p a := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2.choose_spec, fun h => ⟨a.property, a.property, h⟩⟩

/-- The actual base overlap components and their footprints translate with the history. -/
theorem auxiliaryLiftFirst_baseGraphIso_of_translation
    (hP : P = Q) (hψ' : physicalInterfaceCubeTranslate u φ = ψ)
    (X : CylCompleteHistory P φ hφ) (Y : CylCompleteHistory Q ψ hψ)
    (hmid : Y.lower.intermediate = physicalInterfaceCubeTranslate u X.lower.intermediate)
    (hfin : Y.lower.finalSurface = physicalInterfaceCubeTranslate u X.lower.finalSurface)
    (hI : Y.interface = physicalInterfaceCubeTranslate u X.interface)
    (hout : ∀ d ∈ X.lower.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration))
    (hin : ∀ d ∈ X.lower.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration)) :
    ∃ G : cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects ≃g
        cylLiftFirstInterfaceBaseOverlapGraph Y.lower Y.verticalDefects,
      (∀ C q, orientedFaceShift u q ∈
        (cylLiftFirstInterfaceBaseFootprintComponents Y.lower Y.verticalDefects
          (G.connectedComponentEquiv C)).1 ↔
        q ∈ (cylLiftFirstInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1) ∧
      (∀ (keep : (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop),
        let keep' := fun C => keep (G.connectedComponentEquiv.symm C)
        cylLiftFirstInterfaceRestrictedIntermediate Y.lower Y.verticalDefects keep' =
          physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedIntermediate X.lower X.verticalDefects keep) ∧
        cylLiftFirstInterfaceRestrictedOutput Y.lower Y.verticalDefects keep' =
          physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedOutput X.lower X.verticalDefects keep) ∧
        cylLiftFirstInterfaceRestrictedInterface Y keep' =
          physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedInterface X keep)) ∧
      ∀ C, cylLiftFirstInterfaceExpandedFootprint Y (G.connectedComponentEquiv C) =
        orientedFaceShift u '' cylLiftFirstInterfaceExpandedFootprint X C := by
  obtain ⟨G₀, hG₀, E₀, E₁, he₀, he₁⟩ := auxiliaryLiftFirst_lowerGraphIso_of_translation u hP hψ'
    X.lower Y.lower hmid hfin hout hin
  obtain ⟨E₂, hE₂⟩ := auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch P 2 u hP hfin.symm
    X.verticalDefects Y.verticalDefects X.verticalSeparated Y.verticalSeparated
    X.verticalNonempty Y.verticalNonempty (fun d _ => d.periodicBubbleFree.2)
    (Y.interfaceIsPatch.symm.trans
      (hI.trans (congrArg (physicalInterfaceCubeTranslate u) X.interfaceIsPatch)))
  let E : CylLiftFirstInterfaceBaseObject X.lower X.verticalDefects ≃
      CylLiftFirstInterfaceBaseObject Y.lower Y.verticalDefects :=
    Equiv.sumCongr G₀.connectedComponentEquiv E₂
  have assigned (d : CylLiftFirstInterfaceBaseObject X.lower X.verticalDefects)
      (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈
          cylLiftFirstInterfaceBaseAssignedFootprint Y.lower Y.verticalDefects (E d) ↔
        q ∈ cylLiftFirstInterfaceBaseAssignedFootprint X.lower X.verticalDefects d := by
    cases d with
    | inl C => exact hG₀ C q
    | inr d =>
      change orientedFaceShift u q ∈ cylLiftFirstFaces Q 2 ψ (E₂ d).val.support ↔
        q ∈ cylLiftFirstFaces P 2 φ d.val.support
      simpa only [hψ'] using (hE₂ d).2 φ q
  let G : cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects ≃g
      cylLiftFirstInterfaceBaseOverlapGraph Y.lower Y.verticalDefects :=
    ⟨E, fun {a b} => and_congr E.injective.ne_iff
      (overlaps_shift_iff u (assigned a) (assigned b))⟩
  have hbase (C : (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
      (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈
        (cylLiftFirstInterfaceBaseFootprintComponents Y.lower Y.verticalDefects
          (G.connectedComponentEquiv C)).1 ↔
        q ∈ (cylLiftFirstInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
    simp only [cylLiftFirstInterfaceBaseFootprintComponents, Set.mem_iUnion]
    constructor
    · rintro ⟨d', hd', hq'⟩
      obtain ⟨d, rfl⟩ := E.surjective d'
      exact ⟨d, (mem_supp_iso_iff G C d).mp hd', (assigned d q).mp hq'⟩
    · rintro ⟨d, hd, hq⟩
      exact ⟨E d, (mem_supp_iso_iff G C d).mpr hd, (assigned d q).mpr hq⟩
  have mapLower (d : CylHistoryDefect X.lower) :
      G (cylLiftFirstInterfaceLowerBaseObject X.lower X.verticalDefects d) =
        cylLiftFirstInterfaceLowerBaseObject Y.lower Y.verticalDefects (G₀ d) := by
    change Sum.inl (G₀.connectedComponentEquiv _) = _
    rw [iso_connectedComponentEquiv_mk]
    rfl
  have mapVertical (d : ↥X.verticalDefects) : G (Sum.inr d) = Sum.inr (E₂ d) := rfl
  have subsetCopy
      (keep : (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
      let keep' := fun C => keep (G.connectedComponentEquiv.symm C)
      cylLiftFirstInterfaceRestrictedIntermediate Y.lower Y.verticalDefects keep' =
        physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedIntermediate X.lower X.verticalDefects keep) ∧
      cylLiftFirstInterfaceRestrictedOutput Y.lower Y.verticalDefects keep' =
        physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedOutput X.lower X.verticalDefects keep) ∧
      cylLiftFirstInterfaceRestrictedInterface Y keep' =
        physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedInterface X keep) := by
    dsimp only
    let keep' := fun C => keep (G.connectedComponentEquiv.symm C)
    have kept (d : CylLiftFirstInterfaceBaseObject X.lower X.verticalDefects) :
        keep' ((cylLiftFirstInterfaceBaseOverlapGraph Y.lower Y.verticalDefects).connectedComponentMk (G d)) ↔
          keep ((cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d) := by
      rw [← iso_connectedComponentEquiv_mk]
      exact Iff.of_eq (congrArg keep (G.connectedComponentEquiv.symm_apply_apply _))
    have mo (a : CylHistoryOuterDefect X.lower) :
        (E₀ a).val ∈ cylLiftFirstInterfaceRetainedOuterDefects Y.lower Y.verticalDefects keep' ↔
          a.val ∈ cylLiftFirstInterfaceRetainedOuterDefects X.lower X.verticalDefects keep := by
      unfold cylLiftFirstInterfaceRetainedOuterDefects
      rw [filter_subtype_membership Y.lower.outerDefects
        (fun d => keep' ((cylLiftFirstInterfaceBaseOverlapGraph Y.lower Y.verticalDefects).connectedComponentMk
          (cylLiftFirstInterfaceLowerBaseObject Y.lower Y.verticalDefects (Sum.inl d)))) (E₀ a),
        filter_subtype_membership X.lower.outerDefects
        (fun d => keep ((cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (cylLiftFirstInterfaceLowerBaseObject X.lower X.verticalDefects (Sum.inl d)))) a]
      rw [← (he₀ a).1, ← mapLower]
      exact kept _
    have mi (a : CylHistoryInnerDefect X.lower) :
        (E₁ a).val ∈ cylLiftFirstInterfaceRetainedInnerDefects Y.lower Y.verticalDefects keep' ↔
          a.val ∈ cylLiftFirstInterfaceRetainedInnerDefects X.lower X.verticalDefects keep := by
      unfold cylLiftFirstInterfaceRetainedInnerDefects
      rw [filter_subtype_membership Y.lower.innerDefects
        (fun d => keep' ((cylLiftFirstInterfaceBaseOverlapGraph Y.lower Y.verticalDefects).connectedComponentMk
          (cylLiftFirstInterfaceLowerBaseObject Y.lower Y.verticalDefects (Sum.inr d)))) (E₁ a),
        filter_subtype_membership X.lower.innerDefects
        (fun d => keep ((cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (cylLiftFirstInterfaceLowerBaseObject X.lower X.verticalDefects (Sum.inr d)))) a]
      rw [← (he₁ a).1, ← mapLower]
      exact kept _
    have mv (a : ↥X.verticalDefects) :
        (E₂ a).val ∈ cylLiftFirstInterfaceRetainedVerticalDefects Y keep' ↔
          a.val ∈ cylLiftFirstInterfaceRetainedVerticalDefects X keep := by
      unfold cylLiftFirstInterfaceRetainedVerticalDefects
      rw [filter_subtype_membership Y.verticalDefects
        (fun d => keep' ((cylLiftFirstInterfaceBaseOverlapGraph Y.lower Y.verticalDefects).connectedComponentMk
          (Sum.inr d))) (E₂ a),
        filter_subtype_membership X.verticalDefects
        (fun d => keep ((cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (Sum.inr d))) a]
      rw [← mapVertical]
      exact kept _
    have h₀ : cylLiftFirstInterfaceRestrictedIntermediate Y.lower Y.verticalDefects keep' =
        physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedIntermediate X.lower X.verticalDefects keep) := by
      unfold cylLiftFirstInterfaceRestrictedIntermediate
      have h := restrictedPatch_translation u hψ'.symm E₀ (fun a => (he₀ a).2)
        (R := cylLiftFirstInterfaceRetainedOuterDefects X.lower X.verticalDefects keep)
        (R' := cylLiftFirstInterfaceRetainedOuterDefects Y.lower Y.verticalDefects keep')
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) mo
        (cylLiftFirstInterfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep)
        (cylLiftFirstInterfaceRetainedOuterDefects_separated Y.lower Y.verticalDefects keep') φ
      rw [← rebasePatch_on_reference
        (cylLiftFirstInterfaceRetainedOuterDefects Y.lower Y.verticalDefects keep')
        (cylLiftFirstInterfaceRetainedOuterDefects_separated Y.lower Y.verticalDefects keep'),
        ← rebasePatch_on_reference
        (cylLiftFirstInterfaceRetainedOuterDefects X.lower X.verticalDefects keep)
        (cylLiftFirstInterfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep)]
      simpa only [hψ', cylLiftFirstInterfaceRetainedOuterDefects] using h
    have h₁ : cylLiftFirstInterfaceRestrictedOutput Y.lower Y.verticalDefects keep' =
        physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedOutput X.lower X.verticalDefects keep) := by
      unfold cylLiftFirstInterfaceRestrictedOutput
      rw [h₀]
      exact restrictedPatch_translation u hmid E₁ (fun a => (he₁ a).2)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) mi _ _ _
    have h₂ : cylLiftFirstInterfaceRestrictedInterface Y keep' =
        physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedInterface X keep) := by
      unfold cylLiftFirstInterfaceRestrictedInterface
      rw [h₁]
      exact restrictedPatch_translation u hfin E₂ (fun a => (hE₂ a).1)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) mv _ _ _
    exact ⟨h₀, h₁, h₂⟩
  refine ⟨G, hbase, subsetCopy, ?_⟩
  intro C
  have hf : (cylLiftFirstInterfaceBaseFootprintComponents Y.lower Y.verticalDefects
        (G.connectedComponentEquiv C)).1 =
      orientedFaceShift u '' (cylLiftFirstInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
    ext q'
    obtain ⟨q, rfl⟩ := (orientedFaceShift u).surjective q'
    rw [hbase]
    constructor
    · exact fun h => ⟨q, h, rfl⟩
    · rintro ⟨p, hp, heq⟩
      exact (orientedFaceShift u).injective heq ▸ hp
  have hC : (fun D => G.connectedComponentEquiv.symm D = C) =
      (fun D => D = G.connectedComponentEquiv C) := by
    funext D
    exact propext (Equiv.symm_apply_eq G.connectedComponentEquiv)
  have hc := subsetCopy (fun D => D = C)
  dsimp only at hc
  rw [hC] at hc
  unfold cylLiftFirstInterfaceExpandedFootprint
  simp only [hf, hc.1, hc.2.1, hc.2.2, ← hψ']
  exact interfaceExpandedFootprintFromData_translate u _ _ _ _ _

end
end TiltedIsing.Impl.Interface
