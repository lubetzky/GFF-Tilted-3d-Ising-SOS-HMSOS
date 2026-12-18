-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOldConnectivity
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.HistoryConnectivity
import TiltedIsing.Impl.Interface.ConnectedCarrierUnion

/-! # Connectivity after carrying the actual auxiliary inner footprints -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

variable {Γ : Type} [AddCommGroup Γ] {P : Γ →+ Cube}

private theorem cylAdjacentCommon_mem {i : Fin 3}
    {φ : Cube → Bool} (d : CylAxisDefect P i φ)
    (q r : OrientedReferenceFace) (hq : q ∈ cylAxisDefectAddedFaces d)
    (hr : r ∈ orientedReferenceFaces φ) (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    r ∈ axisReferenceFootprint i φ (nbhd2 (cylAxisSupportLift P i d.support)) := by
  obtain ⟨x, hx, hxd⟩ : ∃ x, BondEndpoint q.1 x ∧
      axisPlanePoint i x ∈ cylAxisSupportLift P i d.support := by
    rcases cylAxisDefect_changedFace_incident d q (Or.inl hq) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  refine ⟨hr, ?_, ?_⟩
  · exact mem_nbhd2_of_sqStarDist_le hxd
      (by
        have hd := plaquetteAdj_axis_dist i hqr hx (Or.inl rfl)
        simpa only [sqStarDist, SimpleGraph.dist_comm] using hd.trans (by decide : 1 ≤ 2))
  · exact mem_nbhd2_of_sqStarDist_le hxd
      (by
        have hd := plaquetteAdj_axis_dist i hqr hx (Or.inr rfl)
        simpa only [sqStarDist, SimpleGraph.dist_comm] using hd.trans (by decide : 1 ≤ 2))

/-- Adjacent new faces of separated defects have the same creator. This is
the source's no-switching argument along a run (§3.2.1 [`sec:sos-histories`]). -/
private theorem cylAdjacentAdded_eq {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (CylAxisDefect P i φ))
    (hF : CylAxisDefectFamilySeparated F) (d e : CylAxisDefect P i φ)
    (hd : d ∈ F) (he : e ∈ F) (q r : OrientedReferenceFace)
    (hq : q ∈ cylAxisDefectAddedFaces d) (hr : r ∈ cylAxisDefectAddedFaces e)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) : d = e := by
  by_contra hne
  obtain ⟨x, hx, hxd⟩ : ∃ x, BondEndpoint q.1 x ∧
      axisPlanePoint i x ∈ cylAxisSupportLift P i d.support := by
    rcases cylAxisDefect_changedFace_incident d q (Or.inl hq) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨y, hy, hye⟩ : ∃ y, BondEndpoint r.1 y ∧
      axisPlanePoint i y ∈ cylAxisSupportLift P i e.support := by
    rcases cylAxisDefect_changedFace_incident e r (Or.inl hr) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  apply hF d hd e he hne _ hxd _ hye
  have hdist := plaquetteAdj_axis_dist i hqr hx hy
  by_cases hxy : axisPlanePoint i x = axisPlanePoint i y
  · exact Or.inl (congrArg QuotientAddGroup.mk hxy)
  · refine Or.inr ⟨_, _, rfl, rfl, hxy, ?_⟩
    rw [sqStarDist_eq_supDist] at hdist
    have hpos : max ((axisPlanePoint i x).1 - (axisPlanePoint i y).1).natAbs
        ((axisPlanePoint i x).2 - (axisPlanePoint i y).2).natAbs ≠ 0 := by
      intro hz
      apply hxy
      have hz' : _ = 0 ∧ _ = 0 := ⟨Nat.eq_zero_of_le_zero ((le_max_left _ _).trans_eq hz),
        Nat.eq_zero_of_le_zero ((le_max_right _ _).trans_eq hz)⟩
      exact Prod.ext (by omega) (by omega)
    omega

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "φ" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "P₀" => auxiliaryPeriodMap S
local notation "Q" => cylQuotient (auxiliaryPeriodMap S)
  (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)

private theorem cylOrientedReferenceFaces_mem_of_orbit_eq {σ : Cube → Bool}
    (hσ : CylPeriodic P₀ σ) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace Q q = quotientOrientedFace Q r) :
    q ∈ orientedReferenceFaces σ ↔ r ∈ orientedReferenceFaces σ := by
  obtain ⟨⟨c, i⟩, b⟩ := q
  obtain ⟨⟨d, j⟩, b'⟩ := r
  have htag : b = b' := congrArg Prod.snd he
  have hdir : i = j := congrArg (fun q => q.1.2) he
  subst b'
  subst j
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp (congrArg (fun q => q.1.1) he)
  rw [cylQuotient_physicalPeriods (cylNoVerticalPeriod_auxiliary S h₃)
    (cylFiniteIndex_auxiliary S h₃)] at hp
  obtain ⟨t, ht⟩ := hp
  have hc : d + P₀ t = c := by rw [ht]; abel
  have hc' : d + TiltedIsing.unitVec i + P₀ t = c + TiltedIsing.unitVec i := by
    rw [← hc]
    abel
  change (σ c ≠ σ (c + TiltedIsing.unitVec i) ∧ σ c = b) ↔
    (σ d ≠ σ (d + TiltedIsing.unitVec i) ∧ σ d = b)
  have h₀ : σ c = σ d := hc ▸ hσ t d
  have h₁ : σ (c + TiltedIsing.unitVec i) = σ (d + TiltedIsing.unitVec i) :=
    hc' ▸ hσ t _
  rw [h₀, h₁]

private theorem cylFace_exists_creator (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces (H).intermediate \ orientedReferenceFaces φ) :
    ∃ a : CylHistoryOuterDefect H, q ∈ cylAxisDefectAddedFaces a.val := by
  have hinc : ∃ d ∈ (H).outerDefects,
      axisPlanePoint 0 q.1.1 ∈ cylAxisSupportLift P₀ 0 d.support ∨
      axisPlanePoint 0 (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ cylAxisSupportLift P₀ 0 d.support := by
    by_contra! h
    have he (c : Cube) (hc : ∀ d ∈ (H).outerDefects,
        axisPlanePoint 0 c ∉ cylAxisSupportLift P₀ 0 d.support) : (H).intermediate c = φ c := by
      rw [(H).intermediateIsPatch]
      exact combineCylAxisDefectFamily_eq_off_support _ _ c hc
    exact hq.2 ((orientedReferenceFaces_mem_congr _ _ q
      (he _ fun d hd => (h d hd).1) (he _ fun d hd => (h d hd).2)).mp hq.1)
  obtain ⟨d, hd, hq'⟩ := hinc
  refine ⟨⟨d, hd⟩, ?_, hq.2⟩
  exact (combineCylAxisDefectFamily_face_congr (H).outerDefects (H).outerSeparated d hd q hq').mp
    ((H).intermediateIsPatch ▸ hq.1)

private theorem cylFaceCarrier_eq_singleton (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces (H).intermediate ∩ orientedReferenceFaces φ) :
    cylHistoryFaceCarrier H q = {q} := by
  ext r
  constructor
  · rintro (hr | ⟨a, ha, _⟩)
    · exact hr.1
    · exact (ha.2 hq.2).elim
  · rintro rfl
    exact Or.inl ⟨rfl, hq⟩

private theorem cylFaceCarrier_eq_outerFootprint (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces (H).intermediate \ orientedReferenceFaces φ)
    (a : CylHistoryOuterDefect H) (ha : q ∈ cylAxisDefectAddedFaces a.val) :
    cylHistoryFaceCarrier H q = cylHistoryOuterFootprint H a := by
  ext r
  constructor
  · rintro (hr | ⟨d, hd, hrd⟩)
    · exact (hq.2 hr.2.2).elim
    · suffices he : d = a by exact he ▸ hrd
      apply Subtype.ext
      by_contra hn
      have hav := cylAxisDefect_changedFace_incident a.val q (Or.inl ha)
      have hdv := cylAxisDefect_changedFace_incident d.val q (Or.inl hd)
      have havoid := cylSeparated_defects_avoid_incident_face _ (H).outerSeparated
        a.val d.val a.2 d.2 (fun e => hn e.symm) q.1 hav
      exact hdv.elim havoid.1 havoid.2
  · intro hr
    exact Or.inr ⟨a, ha, hr⟩

include h₃ in
/-- Adjacent intermediate faces have overlapping carriers unless both are
unchanged singleton carriers. This is the local form of replacing every
new-face run by its outer footprint (§3.2.1 [`sec:sos-histories`]). -/
private theorem cylFaceCarrier_adjacent
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces (H).intermediate)
    (hr : r ∈ orientedReferenceFaces (H).intermediate)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    (cylHistoryFaceCarrier H q ∩ cylHistoryFaceCarrier H r).Nonempty ∨
      (cylHistoryFaceCarrier H q = {q} ∧ cylHistoryFaceCarrier H r = {r}) := by
  classical
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · by_cases hrφ : r ∈ orientedReferenceFaces φ
    · exact Or.inr ⟨cylFaceCarrier_eq_singleton X q ⟨hq, hqφ⟩,
        cylFaceCarrier_eq_singleton X r ⟨hr, hrφ⟩⟩
    · obtain ⟨a, ha⟩ := cylFace_exists_creator X r ⟨hr, hrφ⟩
      have hqa := cylAdjacentCommon_mem a.val r q ha hqφ
        (physicalPlaquetteAdj_symm hqr)
      rw [cylFaceCarrier_eq_singleton X q ⟨hq, hqφ⟩,
        cylFaceCarrier_eq_outerFootprint X r ⟨hr, hrφ⟩ a ha]
      exact Or.inl ⟨q, Set.mem_singleton q, hqa⟩
  · obtain ⟨a, ha⟩ := cylFace_exists_creator X q ⟨hq, hqφ⟩
    by_cases hrφ : r ∈ orientedReferenceFaces φ
    · have hra := cylAdjacentCommon_mem a.val q r ha hrφ hqr
      rw [cylFaceCarrier_eq_outerFootprint X q ⟨hq, hqφ⟩ a ha,
        cylFaceCarrier_eq_singleton X r ⟨hr, hrφ⟩]
      exact Or.inl ⟨r, hra, Set.mem_singleton r⟩
    · obtain ⟨b, hb⟩ := cylFace_exists_creator X r ⟨hr, hrφ⟩
      have hab := (Subtype.ext (cylAdjacentAdded_eq (H).outerDefects (H).outerSeparated a.val b.val a.2 b.2 q r ha hb hqr) : a = b)
      rw [cylFaceCarrier_eq_outerFootprint X q ⟨hq, hqφ⟩ a ha,
        cylFaceCarrier_eq_outerFootprint X r ⟨hr, hrφ⟩ b hb, ← hab]
      obtain ⟨_, s, hs, _⟩ := (auxiliaryOuterFootprint_quotientConnected X h₃ a).nonempty
      exact Or.inl ⟨s, hs, hs⟩

/-- Carrier images do not depend on the common-lift representative. -/
private theorem auxiliaryFaceCarrier_orbit_eq
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces (H).intermediate)
    (hr : r ∈ orientedReferenceFaces (H).intermediate)
    (he : quotientOrientedFace Q q =
      quotientOrientedFace Q r) :
    quotientOrientedFace Q '' cylHistoryFaceCarrier H q =
      quotientOrientedFace Q '' cylHistoryFaceCarrier H r := by
  have hφeq := cylOrientedReferenceFaces_mem_of_orbit_eq h₃ (auxiliaryReference_periodic S) q r he
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · rw [cylFaceCarrier_eq_singleton X q ⟨hq,hqφ⟩,
      cylFaceCarrier_eq_singleton X r ⟨hr,hφeq.mp hqφ⟩,
      Set.image_singleton, Set.image_singleton, he]
  · have hrφ : r ∉ orientedReferenceFaces φ := fun h => hqφ (hφeq.mpr h)
    obtain ⟨a,ha⟩ := cylFace_exists_creator X q ⟨hq,hqφ⟩
    have har : r ∈ cylAxisDefectAddedFaces a.val :=
      ⟨(cylOrientedReferenceFaces_mem_of_orbit_eq h₃ a.val.periodicBubbleFree.1 q r he).mp
        ha.1, hrφ⟩
    rw [cylFaceCarrier_eq_outerFootprint X q ⟨hq,hqφ⟩ a ha,
      cylFaceCarrier_eq_outerFootprint X r ⟨hr,hrφ⟩ a har]

/-- Each carrier is connected after passing to physical face orbits. -/
private theorem auxiliaryFaceCarrier_quotientConnected
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces (H).intermediate) :
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q ''
        cylHistoryFaceCarrier H q)).Connected := by
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · rw [cylFaceCarrier_eq_singleton X q ⟨hq,hqφ⟩, Set.image_singleton]
    exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  · obtain ⟨a,ha⟩ := cylFace_exists_creator X q ⟨hq,hqφ⟩
    rw [cylFaceCarrier_eq_outerFootprint X q ⟨hq,hqφ⟩ a ha]
    exact auxiliaryOuterFootprint_quotientConnected X h₃ a

/-- Adjacent intermediate faces have carriers whose union is connected.
The path uses only those two carriers (§3.2.1 [`sec:sos-histories`]). -/
private theorem auxiliaryFaceCarrier_adjacent_unionConnected
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces (H).intermediate)
    (hr : r ∈ orientedReferenceFaces (H).intermediate)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    ((quotientPhysicalFaceGraph Q).induce
      ((quotientOrientedFace Q '' cylHistoryFaceCarrier H q) ∪
       (quotientOrientedFace Q '' cylHistoryFaceCarrier H r))).Connected := by
  rcases cylFaceCarrier_adjacent X h₃ q r hq hr hqr with ⟨s,hs,hs'⟩ | ⟨heq,her⟩
  · exact SimpleGraph.induce_union_connected
      (auxiliaryFaceCarrier_quotientConnected X h₃ q hq).preconnected
      (auxiliaryFaceCarrier_quotientConnected X h₃ r hr).preconnected
      ⟨quotientOrientedFace Q s, ⟨s,hs,rfl⟩, ⟨s,hs',rfl⟩⟩
  · rw [heq,her,Set.image_singleton,Set.image_singleton]
    by_cases he : quotientOrientedFace Q q = quotientOrientedFace Q r
    · change ((quotientPhysicalFaceGraph Q).induce
        ({quotientOrientedFace Q q} ∪ {quotientOrientedFace Q r})).Connected
      rw [he, Set.union_self]
      exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
    · have ha : (quotientPhysicalFaceGraph Q).Adj (quotientOrientedFace Q q)
          (quotientOrientedFace Q r) := SimpleGraph.map_adj_apply' hqr he
      simpa only [Set.singleton_union] using SimpleGraph.induce_pair_connected_of_adj ha

/-- Carrying an inner footprint preserves connectedness on the physical
quotient, including folds and noncontractible components (§3.2.1 [`sec:sos-histories`]). -/
private theorem auxiliaryCarriedFootprint_quotientConnected
    (g : CylHistoryInnerDefect H) :
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q ''
        cylHistoryCarriedFootprint H g)).Connected := by
  let f := quotientOrientedFace Q
  let A := f '' cylHistoryInnerFootprint H g
  let G := quotientPhysicalFaceGraph Q
  let rep (u : ↥A) : OrientedReferenceFace := u.property.choose
  have hm (u : ↥A) : rep u ∈ cylHistoryInnerFootprint H g ∧ f (rep u) = u.val :=
    u.property.choose_spec
  let P (u : ↥A) := f '' cylHistoryFaceCarrier H (rep u)
  have hP (u : ↥A) : (G.induce (P u)).Connected :=
    auxiliaryFaceCarrier_quotientConnected X h₃ (rep u) (hm u).1.1
  have hE {u v : ↥A} (huv : (G.induce A).Adj u v) :
      (G.induce (P u ∪ P v)).Connected := by
    obtain ⟨q,r,hqr,hqu,hrv⟩ := huv.2
    have heq : f (rep u) = f q := (hm u).2.trans hqu.symm
    have her : f (rep v) = f r := (hm v).2.trans hrv.symm
    have hq : q ∈ orientedReferenceFaces (H).intermediate :=
      (cylOrientedReferenceFaces_mem_of_orbit_eq h₃ (H).intermediatePeriodic.1 (rep u) q heq).mp (hm u).1.1
    have hr : r ∈ orientedReferenceFaces (H).intermediate :=
      (cylOrientedReferenceFaces_mem_of_orbit_eq h₃ (H).intermediatePeriodic.1 (rep v) r her).mp (hm v).1.1
    have hu : P u = f '' cylHistoryFaceCarrier H q :=
      auxiliaryFaceCarrier_orbit_eq X h₃ (rep u) q (hm u).1.1 hq heq
    have hv : P v = f '' cylHistoryFaceCarrier H r :=
      auxiliaryFaceCarrier_orbit_eq X h₃ (rep v) r (hm v).1.1 hr her
    rw [hu,hv]
    exact auxiliaryFaceCarrier_adjacent_unionConnected X h₃ q r hq hr hqr
  have hc := carrierUnion_connected_of_edgeUnions (G.induce A) G P
    (auxiliaryInnerFootprint_quotientConnected X h₃ g) hP hE
  have he : (⋃ u, P u) = f '' cylHistoryCarriedFootprint H g := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,y,hy,hyx⟩ := Set.mem_iUnion.mp hx
      exact ⟨y,Set.mem_iUnion₂.mpr ⟨rep u,(hm u).1,hy⟩,hyx⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨q,hq,hy⟩ := Set.mem_iUnion₂.mp hy
      let u : ↥A := ⟨f q,q,hq,rfl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨u,?_⟩
      have hu : P u = f '' cylHistoryFaceCarrier H q :=
        auxiliaryFaceCarrier_orbit_eq X h₃ (rep u) q (hm u).1.1 hq.1 (hm u).2
      rw [hu]
      exact ⟨y,hy,rfl⟩
  rw [he] at hc
  exact hc

/-- Each actual assigned footprint is connected on the physical quotient. -/
private theorem auxiliaryAssignedFootprint_quotientConnected
    (d : CylHistoryDefect H) :
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q ''
        cylHistoryAssignedFootprint H d)).Connected := by
  cases d with
  | inl a => exact auxiliaryOuterFootprint_quotientConnected X h₃ a
  | inr g => exact auxiliaryCarriedFootprint_quotientConnected X h₃ g

/-- Unions along actual history overlap components are connected inside
their footprints on the physical quotient (§3.2.1 [`sec:sos-histories`]). -/
private theorem auxiliaryLowerComponentFootprint_quotientConnected
    (C : (cylHistoryOverlapGraph H).ConnectedComponent) :
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q ''
        cylHistoryFootprint H C)).Connected := by
  have hc := componentFootprint_connected_of_assigned (cylHistoryOverlapGraph H)
    (fun d => quotientOrientedFace Q '' cylHistoryAssignedFootprint H d)
    (quotientPhysicalFaceGraph Q) (auxiliaryAssignedFootprint_quotientConnected X h₃)
    (fun {a b} hab => by
      obtain ⟨q,hqa,hqb⟩ := hab.2
      exact ⟨quotientOrientedFace Q q, ⟨q,hqa,rfl⟩, ⟨q,hqb,rfl⟩⟩) C
  change ((quotientPhysicalFaceGraph Q).induce
    (quotientOrientedFace Q '' ⋃ d ∈ C.supp, cylHistoryAssignedFootprint H d)).Connected
  rw [Set.image_iUnion₂]
  exact hc

/-- The old footprint of each actual auxiliary base component is connected
in the physical face graph on the matching cylinder (the proof of Lemma 3.24 [`lem:interface-components`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryOldBaseFootprint_quotientConnected
    (C : (cylInterfaceBaseOverlapGraph H X.history.verticalDefects).ConnectedComponent) :
    ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q ''
      (cylInterfaceBaseFootprintComponents H X.history.verticalDefects C).1)).Connected := by
  let F := X.history.verticalDefects
  let J := cylInterfaceBaseOverlapGraph H F
  let W := cylInterfaceBaseAssignedFootprint H F
  have hg : ∀ d, ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' W d)).Connected := by
    rintro (d | d)
    · exact auxiliaryLowerComponentFootprint_quotientConnected X h₃ d
    · exact auxiliaryThirdAssignedFootprint_quotientConnected X h₃ d
  change ((quotientPhysicalFaceGraph Q).induce
    (quotientOrientedFace Q '' ⋃ d ∈ C.supp, W d)).Connected
  rw [Set.image_iUnion₂]
  exact componentFootprint_connected_of_assigned J _ _ hg (fun h => by
    obtain ⟨q, ha, hb⟩ := h.2
    exact ⟨quotientOrientedFace Q q, ⟨q, ha, rfl⟩, ⟨q, hb, rfl⟩⟩) C

end TiltedIsing.Impl.Interface
