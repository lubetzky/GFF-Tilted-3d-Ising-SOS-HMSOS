-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarOwnerFaces
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCarrierReadout
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBaseMasks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedOwners
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Sos.PlanarHistoryFamilyTransport
import TiltedIsing.Impl.Sos.SmallLocalitySupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # The carried lower overlap graph on the embedded lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion

private theorem planarIsolate_eq_of_match {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (i : Fin 3) {τ σ τ' σ' : Cube → Bool}
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (patch : σ = combineCylAxisDefectFamily G i τ F hF)
    {A : Type} (D : Finset A) (state : A → Cube → Bool)
    (on : ∀ a ∈ D, ∀ c, axisPlanePoint i c ∈ axisDefectSupport i (state a) τ' → σ' c = state a c)
    (off : ∀ c, (∀ a ∈ D, axisPlanePoint i c ∉ axisDefectSupport i (state a) τ') → σ' c = τ' c)
    (e : ↥D ≃ ↥F)
    (matchOwner : ∀ a : ↥D, Set.MapsTo (QuotientAddGroup.mk : Square → CylAxisSquareTorus G i)
      (axisDefectSupport i (state a.val) τ') (e a).val.support)
    (a : ↥D) (c : Cube) (ref : τ' c = τ c) (trace : σ' c = σ c) :
    state a.val c = (e a).val.configuration c := by
  let r := axisPlanePoint i c
  let π : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  by_cases ha : r ∈ axisDefectSupport i (state a.val) τ'
  · have hd : r ∈ cylAxisSupportLift G i (e a).val.support := matchOwner a ha
    have hp := on a.val a.property c ha
    have hs : σ c = (e a).val.configuration c := by
      rw [patch]
      exact combineCylAxisDefectFamily_eq_on_support F hF (e a).val (e a).property c hd
    exact hp.symm.trans (trace.trans hs)
  · have hleft : state a.val c = τ' c := by
      by_contra hn
      apply ha
      rw [axisDefectSupport_eq_changedCube_image]
      exact ⟨c, hn, rfl⟩
    have hright : (e a).val.configuration c = τ c := by
      by_contra hn
      have hchange : σ c ≠ τ c := by
        rw [patch]
        exact cyl_patch_changed_spin_of_member F hF (e a).val (e a).property c hn
      have hc' : σ' c ≠ τ' c := by rwa [trace, ref]
      have existsOwner : ∃ b ∈ D, r ∈ axisDefectSupport i (state b) τ' := by
        by_contra! hn'
        exact hc' (off c hn')
      obtain ⟨b, hb, hrb⟩ := existsOwner
      let b' : ↥D := ⟨b, hb⟩
      have hq : π r ∈ (e b').val.support := matchOwner b' hrb
      have ha' : π r ∈ (e a).val.support := by
        change r ∈ cylAxisSupportLift G i (e a).val.support
        rw [← (e a).val.supportLiftEq, axisDefectSupport_eq_changedCube_image]
        exact ⟨c, hn, rfl⟩
      have he : e a = e b' := by
        apply Subtype.ext
        by_contra hne
        exact hF (e a).val (e a).property (e b').val (e b').property hne
          (π r) ha' (π r) hq (Or.inl rfl)
      exact ha ((e.injective he).symm ▸ (show r ∈ axisDefectSupport i (state b'.val) τ' from hrb))
    exact hleft.trans (ref.trans hright.symm)

/-- The actual owner labels on the embedded plane, retaining their stage. -/
abbrev AuxiliaryLiftFirstPlanarOwner {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) :=
  H.lower.Defect ⊕ ↥H.vertical

/-- A cube changed by an isolated planar owner, against its own stage reference. -/
def auxiliaryLiftFirstPlanarOwnerChange {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (d : AuxiliaryLiftFirstPlanarOwner H) (c : Cube) : Prop :=
  match d with
  | .inl (.inl a) => a.val.val.val c ≠ φ.spin c
  | .inl (.inr a) => a.val.val.val c ≠ H.lower.intermediate.val c
  | .inr a => a.val.val.val c ≠ H.lower.finalState.val c

/-- The corresponding physical change of an actual cylindrical owner. -/
def auxiliaryLiftFirstCylOwnerChange {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryDefect X.history.lower ⊕ ↥X.history.verticalDefects)
    (c : Cube) : Prop :=
  match d with
  | .inl (.inl a) => a.val.configuration c ≠ auxiliaryReference S c
  | .inl (.inr a) => a.val.configuration c ≠ X.history.lower.intermediate c
  | .inr a => a.val.configuration c ≠ X.history.lower.finalSurface c

/-- The actual planar base component containing a given sorting defect. -/
noncomputable def auxiliaryLiftFirstPlanarOwnerBaseComponent {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (d : AuxiliaryLiftFirstPlanarOwner H) :
    H.overlapGraph.ConnectedComponent :=
  H.overlapGraph.connectedComponentMk (d.elim
    (fun a => .inl (H.lower.overlapGraph.connectedComponentMk a)) Sum.inr)

private theorem planarOuterIsolate_eq_of_match {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) {φ : PlanarFootprintReference} (H : SosFinitePlanarHistory φ)
    (W : Set HexVertex) (e : ↥H.outerDefects ≃ ↥X.history.lower.outerDefects)
    (matchOwner : ∀ a : ↥H.outerDefects,
      AuxiliaryLiftFirstPlanarDefectMatch (auxiliaryPeriodMap S) 0 W
        (axisDefectSupport 0 a.val.val.val φ.spin) (e a).val)
    (ref : ∀ c, MeetsW W c → φ.spin c = auxiliaryReference S c)
    (trace : ∀ c, MeetsW W c → H.intermediate.val c = X.history.lower.intermediate c)
    (a : ↥H.outerDefects) (c : Cube) (hc : MeetsW W c) :
    a.val.val.val c = (e a).val.configuration c :=
  planarIsolate_eq_of_match 0 X.history.lower.outerDefects X.history.lower.outerSeparated
    X.history.lower.intermediateIsPatch H.outerDefects (fun x => x.val.val)
    H.outerPatch.1 H.outerPatch.2 e (fun a => (matchOwner a).1.mapsTo) a c (ref c hc) (trace c hc)

private theorem planarCarriedFaceReadout_of_owners {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) {φ : PlanarFootprintReference} (H : SosFinitePlanarHistory φ)
    (W : Set HexVertex) (e : ↥H.outerDefects ≃ ↥X.history.lower.outerDefects)
    (outer : ∀ a : ↥H.outerDefects,
      AuxiliaryLiftFirstPlanarDefectMatch (auxiliaryPeriodMap S) 0 W
        (axisDefectSupport 0 a.val.val.val φ.spin) (e a).val ∧
      AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W (H.outerFootprint a)
        (cylLiftFirstHistoryOuterFootprint X.history.lower (e a)))
    (ref : ∀ c, MeetsW W c → φ.spin c = auxiliaryReference S c)
    (trace : ∀ c, MeetsW W c → H.intermediate.val c = X.history.lower.intermediate c)
    (a : ↥H.innerDefects) (g : CylHistoryInnerDefect X.history.lower)
    (hinner : AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W (H.innerFootprint a)
      (cylLiftFirstHistoryInnerFootprint X.history.lower g)) :
    AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W (H.carriedFootprint a)
      (cylLiftFirstHistoryCarriedFootprint X.history.lower g) := by
  let h := X.history.lower
  let G := auxiliaryPeriodMap S
  let F := H.innerFootprint a
  let D (d : CylHistoryOuterDefect h) := H.outerFootprint (e.symm d)
  have hD (d : CylHistoryOuterDefect h) :
      cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint h d = cylOrientedFace G '' D d := by
    simpa only [D, e.apply_symm_apply] using (outer (e.symm d)).2.1.symm
  have hc := liftFirst_carriedFootprint_readout h (auxiliaryReference_periodic S) g F D hinner.1.symm hD
  have sameRef (q : OrientedReferenceFace) (hq : q ∈ F) :
      q ∈ orientedReferenceFaces φ.spin ↔ q ∈ orientedReferenceFaces (auxiliaryReference S) := by
    obtain ⟨hl, hr⟩ := meetsW_of_face (hinner.2 q hq)
    exact orientedReferenceFaces_mem_congr _ _ q (ref _ hl) (ref _ hr)
  have sameInter (q : OrientedReferenceFace) (hq : q ∈ F) :
      q ∈ orientedReferenceFaces H.intermediate.val ↔ q ∈ orientedReferenceFaces h.intermediate := by
    obtain ⟨hl, hr⟩ := meetsW_of_face (hinner.2 q hq)
    exact orientedReferenceFaces_mem_congr _ _ q (trace _ hl) (trace _ hr)
  have creator (q : OrientedReferenceFace) (hq : q ∈ F) (d : ↥H.outerDefects) :
      q ∈ orientedReferenceFaces d.val.val.val \ orientedReferenceFaces φ.spin ↔
        q ∈ cylAxisDefectAddedFaces (e d).val := by
    obtain ⟨hl, hr⟩ := meetsW_of_face (hinner.2 q hq)
    have equiv := planarOuterIsolate_eq_of_match X H W e (fun a => (outer a).1) ref trace d
    exact and_congr (orientedReferenceFaces_mem_congr _ _ q (equiv _ hl) (equiv _ hr))
      (not_congr (sameRef q hq))
  have he : H.carriedFootprint a =
      (F ∩ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces (auxiliaryReference S)) ∪
        ⋃ d, ⋃ (_ : ∃ f ∈ F, f ∈ cylAxisDefectAddedFaces d.val), D d := by
    ext r
    constructor
    · intro hr
      obtain ⟨q, hq, hmem⟩ := Set.mem_iUnion₂.mp hr
      rcases hmem with ⟨rfl, hi, hρ⟩ | ⟨d, hd, hnew, hfoot⟩
      · exact Or.inl ⟨⟨hq, (sameInter r hq).mp hi⟩, (sameRef r hq).mp hρ⟩
      · let d' : ↥H.outerDefects := ⟨d, hd⟩
        have hr' : r ∈ D (e d') := by
          change r ∈ H.outerFootprint (e.symm (e d'))
          rw [e.symm_apply_apply]
          exact hfoot
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨e d', ⟨q, hq, (creator q hq d').mp hnew⟩, hr'⟩)
    · rintro (⟨⟨hr, hi⟩, href⟩ | hr)
      · exact Set.mem_iUnion₂.mpr ⟨r, hr, Or.inl ⟨rfl, (sameInter r hr).mpr hi, (sameRef r hr).mpr href⟩⟩
      · obtain ⟨d, ⟨q, hq, hnew⟩, hfoot⟩ := Set.mem_iUnion₂.mp hr
        let d' := e.symm d
        have hq' : q ∈ orientedReferenceFaces d'.val.val.val \ orientedReferenceFaces φ.spin :=
          (creator q hq d').mpr (by simpa only [d', e.apply_symm_apply] using hnew)
        exact Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨d'.val, d'.property, hq', hfoot⟩⟩
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hc.symm
  · intro r hr v hv
    rw [he] at hr
    rcases hr with h | h
    · exact hinner.2 r h.1.1 v hv
    · obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp h
      exact (outer (e.symm d)).2.2 r hd v hv

/-- Oriented faces on a single embedded component have distinct quotient orbits. -/
theorem auxiliaryLiftFirst_planarFaceProjection_injOn {S : InterfaceMatchingSector}
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥) :
    Set.InjOn (cylOrientedFace (auxiliaryPeriodMap S))
      {f | IsWBond (P.liftComponent root) f.1} := by
  intro f hf g hg he
  obtain ⟨d, hd⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift (auxiliaryPeriodMap S) f g).mp he
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty g.1
  have hv' : translateHex d.val v ∈ (projectedPlaquetteTriangles f.1 : Set HexVertex) := by
    rw [← hd]
    change translateHex d.val v ∈
      (projectedPlaquetteTriangles (interfaceTranslateBond (auxiliaryPeriodMap S d) g.1) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom]
    exact ⟨v, hv, rfl⟩
  have hz := mem_componentStabilizer_of_meet P root d.property (hg v hv) (hf _ hv')
  rw [ht, AddSubgroup.mem_bot] at hz
  have hd0 : d = 0 := Subtype.ext (congrArg Subtype.val hz)
  obtain ⟨⟨c, i⟩, o⟩ := g
  simpa [hd0, orientedFaceShift] using hd.symm

private theorem planarReadout_overlap {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (W : Set HexVertex) (inj : Set.InjOn (cylOrientedFace G) {f | IsWBond W f.1})
    {A A' B B' : Set OrientedReferenceFace}
    (hA : AuxiliaryLiftFirstPlanarFaceReadout G W A A')
    (hB : AuxiliaryLiftFirstPlanarFaceReadout G W B B')
    (periodicB : ∀ d : L, ∀ f ∈ B', orientedFaceShift (G d) f ∈ B') :
    (A' ∩ B').Nonempty ↔ (A ∩ B).Nonempty := by
  constructor
  · rintro ⟨q, hqA, hqB⟩
    obtain ⟨a, ha, he⟩ := hA.1.symm ▸ (show cylOrientedFace G q ∈ cylOrientedFace G '' A' from ⟨q, hqA, rfl⟩)
    obtain ⟨b, hb, hf⟩ := hB.1.symm ▸ (show cylOrientedFace G q ∈ cylOrientedFace G '' B' from ⟨q, hqB, rfl⟩)
    have hab := inj (hA.2 a ha) (hB.2 b hb) (he.trans hf.symm)
    exact ⟨a, ha, hab.symm ▸ hb⟩
  · rintro ⟨q, ha, hb⟩
    obtain ⟨a, ha', he⟩ := hA.1 ▸ (show cylOrientedFace G q ∈ cylOrientedFace G '' A from ⟨q, ha, rfl⟩)
    obtain ⟨b, hb', hf⟩ := hB.1 ▸ (show cylOrientedFace G q ∈ cylOrientedFace G '' B from ⟨q, hb, rfl⟩)
    obtain ⟨d, hd⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G a b).mp (he.trans hf.symm)
    exact ⟨a, ha', hd ▸ periodicB d b hb'⟩
-- Statement (Definition 3.14 [`def:history-footprint`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The carried lower overlap graph of the actual planar history is
-- isomorphic to the revised cylindrical lower graph. Every vertex
-- retains its full assigned footprint in quotient coordinates.
theorem auxiliaryLiftFirst_planarHistory_lowerGraph_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    let G := auxiliaryPeriodMap S
    let W := P.liftComponent root
    ∃ (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW W c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      AuxiliaryLiftFirstPlanarHistorySupport X W H ∧
      ∃ (eT : ↥H.lower.outerDefects ≃ ↥X.history.lower.outerDefects)
        (eF : ↥H.lower.innerDefects ≃ ↥X.history.lower.innerDefects)
        (eLower : H.lower.overlapGraph ≃g cylLiftFirstHistoryOverlapGraph X.history.lower)
        (eI : ↥H.vertical ≃ ↥X.history.verticalDefects),
        (∀ d, eLower d = Equiv.sumCongr eT eF d) ∧
        (∀ d c, MeetsW W c →
          (auxiliaryLiftFirstPlanarOwnerChange H d c ↔
            auxiliaryLiftFirstCylOwnerChange X (Equiv.sumCongr (Equiv.sumCongr eT eF) eI d) c)) ∧
        (∀ d, AuxiliaryLiftFirstPlanarFaceReadout G W (H.lower.assignedFootprint d)
          (cylLiftFirstHistoryAssignedFootprint X.history.lower (eLower d))) ∧
        ∀ a : ↥H.vertical,
          AuxiliaryLiftFirstPlanarFaceReadout G W (H.assignedFootprint (.inr a))
            (cylLiftFirstInterfaceBaseAssignedFootprint (h := X.history.lower)
              X.history.verticalDefects (.inr (eI a))) := by
  intro G W
  obtain ⟨H, trace, support, eT, eF, eI, outer, inner, third⟩ :=
    auxiliaryLiftFirst_planarHistory_ownerFaceReadouts_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  let e := Equiv.sumCongr eT eF
  have read (d : H.lower.Defect) :
      AuxiliaryLiftFirstPlanarFaceReadout G W (H.lower.assignedFootprint d)
        (cylLiftFirstHistoryAssignedFootprint X.history.lower (e d)) := by
    rcases d with a | a
    · exact (outer a).2
    · exact planarCarriedFaceReadout_of_owners X H.lower W eT outer
        (fun c hc => (trace c hc).1) (fun c hc => (trace c hc).2.1) a (eF a) (inner a).2
  let eLower : H.lower.overlapGraph ≃g cylLiftFirstHistoryOverlapGraph X.history.lower :=
    { toEquiv := e
      map_rel_iff' := by
        intro d d'
        change (e d ≠ e d' ∧ _) ↔ (d ≠ d' ∧ _)
        exact and_congr (not_congr e.injective.eq_iff) (planarReadout_overlap G W
          (auxiliaryLiftFirst_planarFaceProjection_injOn P root ht) (read d) (read d')
          (fun p f hf => liftFirst_assignedFootprint_shift_mem X.history.lower
            (auxiliaryReference_periodic S) p (e d') f hf)) }
  refine ⟨H, trace, support, eT, eF, eLower, eI, fun _ => rfl, ?_, read, fun a => (third a).2.2⟩
  intro d c hc
  rcases d with (a | a) | a
  · have eq := planarOuterIsolate_eq_of_match X H.lower W eT (fun a => (outer a).1)
      (fun c hc => (trace c hc).1) (fun c hc => (trace c hc).2.1) a c hc
    change (a.val.val.val c ≠ φ.spin c) ↔ ((eT a).val.configuration c ≠ auxiliaryReference S c)
    rw [eq, (trace c hc).1]
  · have eq := planarIsolate_eq_of_match 1 X.history.lower.innerDefects X.history.lower.innerSeparated
      X.history.lower.finalIsPatch H.lower.innerDefects (fun x => x.val.val)
      H.lower.innerPatch.1 H.lower.innerPatch.2 eF (fun a => (inner a).1.1.mapsTo) a c
      (trace c hc).2.1 (trace c hc).2.2.1
    change (a.val.val.val c ≠ H.lower.intermediate.val c) ↔
      ((eF a).val.configuration c ≠ X.history.lower.intermediate c)
    rw [eq, (trace c hc).2.1]
  · have eq := planarIsolate_eq_of_match 2 X.history.verticalDefects X.history.verticalSeparated
      X.history.interfaceIsPatch H.vertical (fun x => x.val.val)
      H.patch.1 H.patch.2 eI (fun a => (third a).1.1.mapsTo) a c
      (trace c hc).2.2.1 (trace c hc).2.2.2
    change (a.val.val.val c ≠ H.lower.finalState.val c) ↔
      ((eI a).val.configuration c ≠ X.history.lower.finalSurface c)
    rw [eq, (trace c hc).2.2.1]

private theorem planarReadout_component {L α β : Type} [AddCommGroup L]
    (G : L →+ Cube) (W : Set HexVertex)
    {J : SimpleGraph α} {J' : SimpleGraph β} (e : J ≃g J')
    (A : α → Set OrientedReferenceFace) (A' : β → Set OrientedReferenceFace)
    (read : ∀ d, AuxiliaryLiftFirstPlanarFaceReadout G W (A d) (A' (e d)))
    (C : J.ConnectedComponent) :
    AuxiliaryLiftFirstPlanarFaceReadout G W (⋃ d ∈ C.supp, A d)
      (⋃ d ∈ (e.connectedComponentEquiv C).supp, A' d) := by
  have mem (d : α) : e d ∈ (e.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  constructor
  · simp only [Set.image_iUnion]
    ext q
    constructor
    · intro hq
      obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
      rw [(read d).1] at hq
      exact Set.mem_iUnion₂.mpr ⟨e d, (mem d).mpr hd, hq⟩
    · intro hq
      obtain ⟨d', hd', hq⟩ := Set.mem_iUnion₂.mp hq
      obtain ⟨d, rfl⟩ := e.toEquiv.surjective d'
      change q ∈ cylOrientedFace G '' A' (e d) at hq
      rw [← (read d).1] at hq
      exact Set.mem_iUnion₂.mpr ⟨d, (mem d).mp hd', hq⟩
  · intro f hf v hv
    obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hf
    exact (read d).2 f hd v hv

-- Statement (§3.3.3 [`sec:interface-components`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Lower connected components and vertical defects are reindexed by a
-- base graph isomorphism. Each actual planar base component gives the
-- entire original-reference mask of its cylindrical counterpart.
theorem auxiliaryLiftFirst_planarHistory_baseGraph_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    let G := auxiliaryPeriodMap S
    let W := P.liftComponent root
    ∃ (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW W c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      AuxiliaryLiftFirstPlanarHistorySupport X W H ∧
      ∃ (eBase : H.overlapGraph ≃g cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects)
        (eOwner : AuxiliaryLiftFirstPlanarOwner H ≃ (CylHistoryDefect X.history.lower ⊕ ↥X.history.verticalDefects)),
        (∀ d, eBase.connectedComponentEquiv (auxiliaryLiftFirstPlanarOwnerBaseComponent H d) =
          auxiliaryLiftFirstOwnerBaseComponent X (eOwner d)) ∧
        (∀ d c, MeetsW W c →
          (auxiliaryLiftFirstPlanarOwnerChange H d c ↔ auxiliaryLiftFirstCylOwnerChange X (eOwner d) c)) ∧
        (∀ d, AuxiliaryLiftFirstPlanarFaceReadout G W (H.assignedFootprint d)
          (cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects (eBase d))) ∧
        ∀ C, AuxiliaryLiftFirstPlanarFaceReadout G W (H.componentFootprint C)
          (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects
            (eBase.connectedComponentEquiv C)).1 := by
  intro G W
  obtain ⟨H, trace, support, eT, eF, eLower, eI, heLower, changeOwner, lower, third⟩ :=
    auxiliaryLiftFirst_planarHistory_lowerGraph_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  let e := Equiv.sumCongr eLower.connectedComponentEquiv eI
  have read (d : H.BaseObject) :
      AuxiliaryLiftFirstPlanarFaceReadout G W (H.assignedFootprint d)
        (cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects (e d)) := by
    rcases d with C | a
    · exact planarReadout_component G W eLower H.lower.assignedFootprint
        (cylLiftFirstHistoryAssignedFootprint X.history.lower) lower C
    · exact third a
  let eBase : H.overlapGraph ≃g cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects :=
    { toEquiv := e
      map_rel_iff' := by
        intro d d'
        change (e d ≠ e d' ∧ _) ↔ (d ≠ d' ∧ _)
        exact and_congr (not_congr e.injective.eq_iff) (planarReadout_overlap G W
          (auxiliaryLiftFirst_planarFaceProjection_injOn P root ht) (read d) (read d')
          (fun p f hf => liftFirst_baseAssigned_shift X (e d') p f hf)) }
  let eOwner := Equiv.sumCongr (Equiv.sumCongr eT eF) eI
  refine ⟨H, trace, support, eBase, eOwner, ?_, changeOwner, read,
    fun C => planarReadout_component G W eBase H.assignedFootprint
      (cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects) read C⟩
  intro d
  rcases d with (a | a) | a
  · change (cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).connectedComponentMk
      (.inl ((cylLiftFirstHistoryOverlapGraph X.history.lower).connectedComponentMk (eLower (.inl a)))) = _
    rw [heLower]
    rfl
  · change (cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).connectedComponentMk
      (.inl ((cylLiftFirstHistoryOverlapGraph X.history.lower).connectedComponentMk (eLower (.inr a)))) = _
    rw [heLower]
    rfl
  · rfl

end TiltedIsing.Impl.RG
