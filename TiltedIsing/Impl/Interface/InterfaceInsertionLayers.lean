-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetRoundTrip
import TiltedIsing.Impl.Interface.ComponentColumnPreservation

/-! # Layer formulas for the independent insertion of group histories

The proof of Lemma 3.24 [`lem:interface-components`] (independent insertion of complete geometric groups) and
the proof of Lemma 3.24 [`lem:interface-components`] (a vertical column carries its reference face in the footprint of
whichever group changes it).

For a compatible finite collection `S` of isolated group histories, `interfaceBudgetComposeHistory`
inserts them over the reference.  Every complete history is built in three layers (outer, inner,
vertical), each layer a `combineAxisDefectFamily` patch.  This file proves, cube by cube:

* if some group `G` of `S` carries the reference face of the vertical column of a cube `c`
  (`InterfaceAtomOwns`), then the inserted interface at `c` equals the interface of `G` at `c`
  (`interfaceCompose_interface_eq_of_owner`);
* if no group carries it, the inserted interface at `c` is the reference
  (`interfaceCompose_interface_eq_of_no_owner`).

Two distinct groups of a compatible collection never carry the same column face (their footprints
are disjoint), so the owner is unique.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ

/-- A defect `d` of sorting direction `i` covers the cube `c` when the transverse square of `c`
lies in the lift of the support of `d`. -/
def AxisCovers {ψ : Cube → Bool} (i : Fin 3) (d : AxisTorusDefect n Θ₁ Θ₂ i ψ) (c : Cube) : Prop :=
  axisPlanePoint i c ∈ axisSupportLift i d.support

/-- A group history `G` owns a vertical column `z` when the reference face of that column lies in
the footprint of `G` (it is then the only group of a compatible collection touching `z`). -/
def InterfaceAtomOwns (G : Atom) (z : Square) : Prop :=
  columnReferenceFace φ.1 z ∈ interfaceProposedGroupFootprint G

/-- Two distinct groups of a collection with disjoint footprints never own the same column. -/
theorem interfaceAtomOwns_unique {G H : Atom}
    (hGH : Disjoint (interfaceProposedGroupFootprint G) (interfaceProposedGroupFootprint H))
    (z : Square) (hG : InterfaceAtomOwns G z) (hH : InterfaceAtomOwns H z) : False :=
  (Set.disjoint_left.mp hGH) hG hH

section Ownership

/-- An outer state of `G` that changes a cube of the column `z` forces `G` to own `z`
(`historyDefectChangesColumn_face_mem`, the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem interfaceAtomOwns_of_outer_change (G : Atom)
    (o : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) (ho : o ∈ G.history.lower.outerDefects) (c : Cube)
    (hc : o.configuration c ≠ φ.1 c) : InterfaceAtomOwns G (axisPlanePoint 2 c) := by
  have hface := historyDefectChangesColumn_face_mem G.history.lower (axisPlanePoint 2 c)
    (Sum.inl ⟨o, ho⟩) ⟨c.2.2, hc⟩
  have hsub := historyAssignedFootprint_subset_component G.history.lower (Sum.inl ⟨o, ho⟩) hface
  exact interfaceProposedGroup_lowerFootprint_subset G _ hsub

/-- An inner state of `G` that changes a cube of the column `z` (relative to the intermediate
surface) forces `G` to own `z`. -/
theorem interfaceAtomOwns_of_inner_change (G : Atom)
    (e : AxisTorusDefect n Θ₁ Θ₂ 1 G.history.lower.intermediate)
    (he : e ∈ G.history.lower.innerDefects) (c : Cube)
    (hc : e.configuration c ≠ G.history.lower.intermediate c) :
    InterfaceAtomOwns G (axisPlanePoint 2 c) := by
  have hface := historyDefectChangesColumn_face_mem G.history.lower (axisPlanePoint 2 c)
    (Sum.inr ⟨e, he⟩) ⟨c.2.2, hc⟩
  have hsub := historyAssignedFootprint_subset_component G.history.lower (Sum.inr ⟨e, he⟩) hface
  exact interfaceProposedGroup_lowerFootprint_subset G _ hsub

/-- A vertical state of `G` covering a cube forces `G` to own the column of that cube
(`interfaceBaseAssignedFootprint_columnFace`, §3.3.3 [`sec:interface-components`]). -/
theorem interfaceAtomOwns_of_vertical_cover (G : Atom)
    (v : AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface)
    (hv : v ∈ G.history.verticalDefects) (c : Cube) (hc : AxisCovers 2 v c) :
    InterfaceAtomOwns G (axisPlanePoint 2 c) := by
  have hz : axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 v.support) :=
    mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])
  have hface := interfaceBaseAssignedFootprint_columnFace G.history.lower
    G.history.verticalDefects ⟨v, hv⟩ (axisPlanePoint 2 c) hz
  exact interfaceProposedGroup_verticalFootprint_subset G ⟨v, hv⟩ hface

end Ownership

section InsertedLower

/-- The inner layer of the inserted lower history at a cube `c`, read from the explicit rebased
inner family: (1) an inner state of a group covering `c` determines the inserted final surface at
`c`; (2) if some group has an inner state covering `c`, the final surface at `c` is the value of a
covering inner state of a group `j` whose intermediate surface agrees with the inserted one at `c`;
(3) if no group covers `c`, the inserted final surface is the inserted intermediate one. -/
theorem interfaceInsertedLower_inner_layer {ι : Type*} (I : Finset ι) (G : ι → Atom)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i)) (interfaceProposedGroupFootprint (G j)))
    (c : Cube) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    (∀ i ∈ I, ∀ e ∈ (G i).history.lower.innerDefects, AxisCovers 1 e c →
        L.finalSurface c = e.configuration c) ∧
    ((∃ i ∈ I, ∃ e ∈ (G i).history.lower.innerDefects, AxisCovers 1 e c) →
      ∃ j ∈ I, ∃ d ∈ (G j).history.lower.innerDefects, AxisCovers 1 d c ∧
        L.finalSurface c = d.configuration c ∧
        L.intermediate c = (G j).history.lower.intermediate c) ∧
    ((∀ i ∈ I, ∀ e ∈ (G i).history.lower.innerDefects, ¬ AxisCovers 1 e c) →
      L.finalSurface c = L.intermediate c) := by
  classical
  intro L
  let J := interfaceProposedLowerIndexFinset I G
  let X := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let H := sosIndependentIntermediate J X hdisj
  let houter := sosIndependentOuterFamily_intermediate J X hdisj
  let hHperiodic := Classical.choose houter
  let houterSpec := Classical.choose_spec houter
  let hHmsos := houterSpec.1
  let K := sosIndependentRebasedInnerFamily J X hdisj hHperiodic hHmsos
  let hK := sosIndependentRebasedInnerFamily_separated J X hdisj hHperiodic hHmsos
  have hspec := interfaceProposedLowerInsertedHistory_spec I G hgroups
  have hInt : L.intermediate = H := hspec.2.1
  have hFinal := hspec.2.2.2.1
  -- every covering member of the rebased family descends from a covering state of a group
  have hfwd : ∀ a : SosIndependentInnerIndex J X,
      AxisCovers 1 (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a) c →
      ∃ j ∈ I, ∃ d ∈ (G j).history.lower.innerDefects, AxisCovers 1 d c ∧
        (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a).configuration c =
          d.configuration c ∧
        H c = (G j).history.lower.intermediate c := by
    intro a ha
    obtain ⟨j, hj, d, hsupp, hcfg, hint⟩ :=
      interfaceProposedLowerInsertedIndex_raw I G J rfl hdisj hHperiodic hHmsos a a.1.property
    have hcd : axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support := by
      have : axisPlanePoint 1 c ∈ axisSupportLift 1
          (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a).support := ha
      rwa [hsupp] at this
    exact ⟨j, hj, d.val, d.property, hcd, hcfg c hcd, hint c hcd⟩
  have hmem : ∀ a : SosIndependentInnerIndex J X,
      sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a ∈ K :=
    fun a => Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi e he hcov
    obtain ⟨a, -, hsupp, hcfg⟩ := interfaceProposedLowerRaw_insertedIndex I G hgroups i hi
      hHperiodic hHmsos ⟨e, he⟩
    have hcov' : AxisCovers 1
        (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a) c := by
      change axisPlanePoint 1 c ∈ axisSupportLift 1 _
      rw [hsupp]
      exact hcov
    rw [hFinal]
    exact (combineAxisDefectFamily_eq_on_support K hK _ (hmem a) c hcov').trans
      (hcfg c hcov)
  · rintro ⟨i, hi, e, he, hcov⟩
    obtain ⟨a, -, hsupp, hcfg⟩ := interfaceProposedLowerRaw_insertedIndex I G hgroups i hi
      hHperiodic hHmsos ⟨e, he⟩
    have hcov' : AxisCovers 1
        (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a) c := by
      change axisPlanePoint 1 c ∈ axisSupportLift 1 _
      rw [hsupp]
      exact hcov
    obtain ⟨j, hj, d, hd, hcd, hcfgd, hintd⟩ := hfwd a hcov'
    refine ⟨j, hj, d, hd, hcd, ?_, ?_⟩
    · rw [hFinal]
      exact (combineAxisDefectFamily_eq_on_support K hK _ (hmem a) c hcov').trans hcfgd
    · rw [hInt]
      exact hintd
  · intro hno
    rw [hFinal, hInt]
    apply combineAxisDefectFamily_eq_off_support
    intro d hd hcov
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j, hj, d', hd', hcd, -⟩ := hfwd a hcov
    exact hno j hj d' hd' hcd

end InsertedLower

section InsertedVertical

/-- A rebased vertical state agrees with the original state on the lift of its support. -/
theorem interfaceProposedRebasedVerticalDefect_of_localAgreement_configuration
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    {old : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 2 old)
    (hLoc : ∀ c : Cube, axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
      old c = L.finalSurface c) (c : Cube) (hc : AxisCovers 2 d c) :
    (interfaceProposedRebasedVerticalDefect_of_localAgreement L d hLoc).configuration c =
      d.configuration c := by
  unfold interfaceProposedRebasedVerticalDefect_of_localAgreement
  simp only [sosPositiveLocality_rebaseDefect]
  exact rebaseAxisDefectPatch_eq_on_support _ _ _ d (Finset.mem_singleton_self d) c hc

/-- The vertical layer of an inserted history at a cube `c`: a vertical state of some group
covering `c` determines the patched interface, and if no group covers `c` the patch is the
inserted lower final surface. -/
theorem interfaceInsertedVertical_layer {ι : Type*} (I : Finset ι) (G : ι → Atom)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i)) (interfaceProposedGroupFootprint (G j)))
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = L.finalSurface c) (c : Cube) :
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
      I G hgroups L hLocal
    (∀ i ∈ I, ∀ v ∈ (G i).history.verticalDefects, AxisCovers 2 v c →
        combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV c = v.configuration c) ∧
    ((∀ i ∈ I, ∀ v ∈ (G i).history.verticalDefects, ¬ AxisCovers 2 v c) →
        combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV c = L.finalSurface c) := by
  classical
  intro V hV
  refine ⟨?_, ?_⟩
  · intro i hi v hv hcov
    let a : InterfaceProposedVerticalIndex I G := ⟨⟨i, hi⟩, ⟨v, hv⟩⟩
    have hmem : interfaceProposedRebasedVerticalDefect_of_localAgreement L a.2.val (hLocal a) ∈ V :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hcov' : AxisCovers 2
        (interfaceProposedRebasedVerticalDefect_of_localAgreement L a.2.val (hLocal a)) c := by
      change axisPlanePoint 2 c ∈ axisSupportLift 2 _
      rw [interfaceProposedRebasedVerticalDefect_of_localAgreement_support]
      exact hcov
    exact (combineAxisDefectFamily_eq_on_support V hV _ hmem c hcov').trans
      (interfaceProposedRebasedVerticalDefect_of_localAgreement_configuration L a.2.val
        (hLocal a) c hcov)
  · intro hno
    apply combineAxisDefectFamily_eq_off_support
    intro d hd hcov
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hd
    have hcov' : AxisCovers 2 a.2.val c := by
      change axisPlanePoint 2 c ∈ axisSupportLift 2 _
      have := hcov
      change axisPlanePoint 2 c ∈ axisSupportLift 2
        (interfaceProposedRebasedVerticalDefect_of_localAgreement L a.2.val (hLocal a)).support
        at this
      rwa [interfaceProposedRebasedVerticalDefect_of_localAgreement_support] at this
    exact hno a.1.1 a.1.2 a.2.val a.2.property hcov'

end InsertedVertical

section SingleHistory

/-- Layer formulas of a single complete history: an outer state covering a cube determines the
intermediate surface there, and without cover the intermediate surface is the reference. -/
theorem completeHistory_intermediate_of_cover (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (o : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) (ho : o ∈ H.lower.outerDefects) (c : Cube)
    (hc : AxisCovers 0 o c) : H.lower.intermediate c = o.configuration c := by
  rw [H.lower.intermediateIsPatch]
  exact combineAxisDefectFamily_eq_on_support _ _ o ho c hc

theorem completeHistory_intermediate_of_no_cover (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) (hno : ∀ o ∈ H.lower.outerDefects, ¬ AxisCovers 0 o c) :
    H.lower.intermediate c = φ.1 c := by
  rw [H.lower.intermediateIsPatch]
  exact combineAxisDefectFamily_eq_off_support _ _ c hno

/-- An inner state covering a cube determines the final surface there. -/
theorem completeHistory_final_of_cover (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (e : AxisTorusDefect n Θ₁ Θ₂ 1 H.lower.intermediate) (he : e ∈ H.lower.innerDefects)
    (c : Cube) (hc : AxisCovers 1 e c) : H.lower.finalSurface c = e.configuration c := by
  rw [H.lower.finalIsPatch]
  exact combineAxisDefectFamily_eq_on_support _ _ e he c hc

theorem completeHistory_final_of_no_cover (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) (hno : ∀ e ∈ H.lower.innerDefects, ¬ AxisCovers 1 e c) :
    H.lower.finalSurface c = H.lower.intermediate c := by
  rw [H.lower.finalIsPatch]
  exact combineAxisDefectFamily_eq_off_support _ _ c hno

/-- A vertical state covering a cube determines the interface there. -/
theorem completeHistory_interface_of_cover (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (v : AxisTorusDefect n Θ₁ Θ₂ 2 H.lower.finalSurface) (hv : v ∈ H.verticalDefects)
    (c : Cube) (hc : AxisCovers 2 v c) : H.interface c = v.configuration c := by
  rw [H.interfaceIsPatch]
  exact combineAxisDefectFamily_eq_on_support _ _ v hv c hc

theorem completeHistory_interface_of_no_cover (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) (hno : ∀ v ∈ H.verticalDefects, ¬ AxisCovers 2 v c) :
    H.interface c = H.lower.finalSurface c := by
  rw [H.interfaceIsPatch]
  exact combineAxisDefectFamily_eq_off_support _ _ c hno

end SingleHistory

section Compose

variable (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
  (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W)

/-- Outer layer of the inserted history: the outer states of the groups are exactly those of the
inserted history. -/
theorem interfaceCompose_outer_layer (c : Cube) :
    (∀ G ∈ S.1, ∀ o ∈ G.history.lower.outerDefects, AxisCovers 0 o c →
        (interfaceBudgetComposeHistory W S).lower.intermediate c = o.configuration c) ∧
    ((∀ G ∈ S.1, ∀ o ∈ G.history.lower.outerDefects, ¬ AxisCovers 0 o c) →
        (interfaceBudgetComposeHistory W S).lower.intermediate c = φ.1 c) := by
  have hOuter := (interfaceBudgetComposeHistory_spec W S).2.1
  refine ⟨?_, ?_⟩
  · intro G hG o ho hcov
    have ho' : o ∈ (interfaceBudgetComposeHistory W S).lower.outerDefects := by
      rw [hOuter]
      exact Finset.mem_biUnion.mpr ⟨G, hG, ho⟩
    rw [(interfaceBudgetComposeHistory W S).lower.intermediateIsPatch]
    exact combineAxisDefectFamily_eq_on_support _ _ o ho' c hcov
  · intro hno
    rw [(interfaceBudgetComposeHistory W S).lower.intermediateIsPatch]
    apply combineAxisDefectFamily_eq_off_support
    intro o ho hcov
    rw [hOuter] at ho
    obtain ⟨G, hG, ho⟩ := Finset.mem_biUnion.mp ho
    exact hno G hG o ho hcov

/-- The lower history of the inserted history is the explicit lower insertion. -/
theorem interfaceCompose_lower_eq :
    (interfaceBudgetComposeHistory W S).lower =
      interfaceProposedLowerInsertedHistory S.1 (fun G => G)
        (interfaceBudgetCollection_projectedDisjoint_lifted W S) :=
  (interfaceBudgetComposeHistory_spec W S).1

/-- Inner layer of the inserted history (`interfaceInsertedLower_inner_layer`). -/
theorem interfaceCompose_inner_layer (c : Cube) :
    (∀ G ∈ S.1, ∀ e ∈ G.history.lower.innerDefects, AxisCovers 1 e c →
        (interfaceBudgetComposeHistory W S).lower.finalSurface c = e.configuration c) ∧
    ((∃ G ∈ S.1, ∃ e ∈ G.history.lower.innerDefects, AxisCovers 1 e c) →
      ∃ G' ∈ S.1, ∃ d ∈ G'.history.lower.innerDefects, AxisCovers 1 d c ∧
        (interfaceBudgetComposeHistory W S).lower.finalSurface c = d.configuration c ∧
        (interfaceBudgetComposeHistory W S).lower.intermediate c =
          G'.history.lower.intermediate c) ∧
    ((∀ G ∈ S.1, ∀ e ∈ G.history.lower.innerDefects, ¬ AxisCovers 1 e c) →
      (interfaceBudgetComposeHistory W S).lower.finalSurface c =
        (interfaceBudgetComposeHistory W S).lower.intermediate c) := by
  rw [interfaceCompose_lower_eq W S]
  exact interfaceInsertedLower_inner_layer S.1 (fun G => G)
    (interfaceBudgetCollection_projectedDisjoint_lifted W S) c

/-- Vertical layer of the inserted history (`interfaceInsertedVertical_layer`). -/
theorem interfaceCompose_vertical_layer (c : Cube) :
    (∀ G ∈ S.1, ∀ v ∈ G.history.verticalDefects, AxisCovers 2 v c →
        (interfaceBudgetComposeHistory W S).interface c = v.configuration c) ∧
    ((∀ G ∈ S.1, ∀ v ∈ G.history.verticalDefects, ¬ AxisCovers 2 v c) →
        (interfaceBudgetComposeHistory W S).interface c =
          (interfaceBudgetComposeHistory W S).lower.finalSurface c) := by
  have hspec := interfaceBudgetComposeHistory_spec W S
  have hI := hspec.2.2.2.2.2.2
  have hL := hspec.1
  have hlay := interfaceInsertedVertical_layer S.1 (fun G => G)
    (interfaceBudgetCollection_projectedDisjoint_lifted W S)
    (interfaceProposedLowerInsertedHistory S.1 (fun G => G)
      (interfaceBudgetCollection_projectedDisjoint_lifted W S))
    (interfaceProposedInsertedLower_localAgreement S.1 (fun G => G)
      (interfaceBudgetCollection_projectedDisjoint_lifted W S)) c
  rw [hI, hL]
  exact hlay

/-- **Owner case.** If a group `G` of a compatible collection owns the vertical column of a cube
`c`, the inserted interface agrees at `c` with the interface of `G`: no other group touches the
column (disjoint footprints), so only the layers of `G` act there (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceCompose_interface_eq_of_owner (G : Atom) (hG : G ∈ S.1) (c : Cube)
    (hown : InterfaceAtomOwns G (axisPlanePoint 2 c)) :
    (interfaceBudgetComposeHistory W S).interface c = G.history.interface c := by
  have hdisj := interfaceBudgetCollection_projectedDisjoint_lifted W S
  have hnot : ∀ G' ∈ S.1, G' ≠ G → ¬ InterfaceAtomOwns G' (axisPlanePoint 2 c) :=
    fun G' hG' hne ho' => interfaceAtomOwns_unique (hdisj G' hG' G hG hne) _ ho' hown
  obtain ⟨hO1, hO2⟩ := interfaceCompose_outer_layer W S c
  obtain ⟨hI1, hI2, hI3⟩ := interfaceCompose_inner_layer W S c
  obtain ⟨hV1, hV2⟩ := interfaceCompose_vertical_layer W S c
  -- outer layer
  have hint : (interfaceBudgetComposeHistory W S).lower.intermediate c =
      G.history.lower.intermediate c := by
    by_cases hcovG : ∃ o ∈ G.history.lower.outerDefects, AxisCovers 0 o c
    · obtain ⟨o, ho, hcov⟩ := hcovG
      rw [hO1 G hG o ho hcov, completeHistory_intermediate_of_cover G.history o ho c hcov]
    · push Not at hcovG
      rw [completeHistory_intermediate_of_no_cover G.history c hcovG]
      by_cases hcovY : ∃ G' ∈ S.1, ∃ o ∈ G'.history.lower.outerDefects, AxisCovers 0 o c
      · obtain ⟨G', hG', o, ho, hcov⟩ := hcovY
        rw [hO1 G' hG' o ho hcov]
        have hne : G' ≠ G := by
          rintro rfl
          exact hcovG o ho hcov
        by_contra hneq
        exact hnot G' hG' hne (interfaceAtomOwns_of_outer_change G' o ho c hneq)
      · push Not at hcovY
        exact hO2 hcovY
  -- inner layer
  have hfin : (interfaceBudgetComposeHistory W S).lower.finalSurface c =
      G.history.lower.finalSurface c := by
    by_cases hcovG : ∃ e ∈ G.history.lower.innerDefects, AxisCovers 1 e c
    · obtain ⟨e, he, hcov⟩ := hcovG
      rw [hI1 G hG e he hcov, completeHistory_final_of_cover G.history e he c hcov]
    · push Not at hcovG
      rw [completeHistory_final_of_no_cover G.history c hcovG]
      by_cases hΦ : ∃ G' ∈ S.1, ∃ e ∈ G'.history.lower.innerDefects, AxisCovers 1 e c
      · obtain ⟨G', hG', d, hd, hcd, hfd, hintd⟩ := hI2 hΦ
        rw [hfd]
        have hne : G' ≠ G := by
          rintro rfl
          exact hcovG d hd hcd
        have hdc : d.configuration c = G'.history.lower.intermediate c := by
          by_contra h
          exact hnot G' hG' hne (interfaceAtomOwns_of_inner_change G' d hd c h)
        rw [hdc, ← hintd, hint]
      · push Not at hΦ
        rw [hI3 hΦ, hint]
  -- vertical layer
  by_cases hcovG : ∃ v ∈ G.history.verticalDefects, AxisCovers 2 v c
  · obtain ⟨v, hv, hcov⟩ := hcovG
    rw [hV1 G hG v hv hcov, completeHistory_interface_of_cover G.history v hv c hcov]
  · push Not at hcovG
    rw [completeHistory_interface_of_no_cover G.history c hcovG, ← hfin]
    by_cases hΦ : ∃ G' ∈ S.1, ∃ v ∈ G'.history.verticalDefects, AxisCovers 2 v c
    · obtain ⟨G', hG', v, hv, hcv⟩ := hΦ
      exfalso
      have hne : G' ≠ G := by
        rintro rfl
        exact hcovG v hv hcv
      exact hnot G' hG' hne (interfaceAtomOwns_of_vertical_cover G' v hv c hcv)
    · push Not at hΦ
      exact hV2 hΦ

/-- **No-owner case.** If no group of the collection owns the vertical column of `c`, the inserted
interface at `c` is the reference. -/
theorem interfaceCompose_interface_eq_of_no_owner (c : Cube)
    (hno : ∀ G ∈ S.1, ¬ InterfaceAtomOwns G (axisPlanePoint 2 c)) :
    (interfaceBudgetComposeHistory W S).interface c = φ.1 c := by
  obtain ⟨hO1, hO2⟩ := interfaceCompose_outer_layer W S c
  obtain ⟨hI1, hI2, hI3⟩ := interfaceCompose_inner_layer W S c
  obtain ⟨hV1, hV2⟩ := interfaceCompose_vertical_layer W S c
  have hint : (interfaceBudgetComposeHistory W S).lower.intermediate c = φ.1 c := by
    by_cases hcov : ∃ G ∈ S.1, ∃ o ∈ G.history.lower.outerDefects, AxisCovers 0 o c
    · obtain ⟨G, hG, o, ho, hcov⟩ := hcov
      rw [hO1 G hG o ho hcov]
      by_contra h
      exact hno G hG (interfaceAtomOwns_of_outer_change G o ho c h)
    · push Not at hcov
      exact hO2 hcov
  have hfin : (interfaceBudgetComposeHistory W S).lower.finalSurface c = φ.1 c := by
    by_cases hΦ : ∃ G ∈ S.1, ∃ e ∈ G.history.lower.innerDefects, AxisCovers 1 e c
    · obtain ⟨G', hG', d, hd, hcd, hfd, hintd⟩ := hI2 hΦ
      rw [hfd]
      have hdc : d.configuration c = G'.history.lower.intermediate c := by
        by_contra h
        exact hno G' hG' (interfaceAtomOwns_of_inner_change G' d hd c h)
      rw [hdc, ← hintd, hint]
    · push Not at hΦ
      rw [hI3 hΦ, hint]
  by_cases hΦ : ∃ G ∈ S.1, ∃ v ∈ G.history.verticalDefects, AxisCovers 2 v c
  · obtain ⟨G, hG, v, hv, hcv⟩ := hΦ
    exact absurd (interfaceAtomOwns_of_vertical_cover G v hv c hcv) (hno G hG)
  · push Not at hΦ
    rw [hV2 hΦ, hfin]

end Compose

end
end TiltedIsing.Impl.Interface

/-!
## Statement — layer formulas of the independent insertion (the proof of Lemma 3.24 [`lem:interface-components`])

* `InterfaceAtomOwns G z`: the reference face of the vertical column `z` lies in the assigned
  footprint of the group history `G` (`interfaceProposedGroupFootprint`, the union of the assigned
  footprints of the base objects of `G`, §3.3.3 [`sec:interface-components`]). `interfaceAtomOwns_unique`: groups of a
  compatible collection (disjoint footprints) never own the same column.
* `interfaceAtomOwns_of_outer_change`, `..._of_inner_change`, `..._of_vertical_cover` (PROVEN): an
  outer or inner state changing a cube of a column (relative to its own stage reference), or a
  vertical state whose support lift covers the column, forces its group to own the column. They
  reduce to `historyDefectChangesColumn_face_mem` and `interfaceBaseAssignedFootprint_columnFace`
  (the column's horizontal face lies in every assigned footprint touching the column).
* `completeHistory_*_of_cover/_of_no_cover` (PROVEN): the three-layer patch formulas of a complete
  history (`intermediateIsPatch`, `finalIsPatch`, `interfaceIsPatch`).
* `interfaceInsertedLower_inner_layer` and `interfaceInsertedVertical_layer` (PROVEN): the inner and
  vertical layers of the explicit independent insertion, read from the rebased families
  (`interfaceProposedLowerInsertedIndex_raw`, `interfaceProposedLowerRaw_insertedIndex`,
  `interfaceProposedRebasedVerticalDefect_of_localAgreement_support`); `interfaceCompose_outer_layer`
  is the outer layer (union of the outer families, `interfaceBudgetComposeHistory_spec`).
* `interfaceCompose_interface_eq_of_owner` (PROVEN): for a compatible collection `S` and a cube `c`,
  if some `G ∈ S` owns the column of `c`, the interface of `interfaceBudgetComposeHistory W S` at `c`
  equals the interface of `G` at `c`. `interfaceCompose_interface_eq_of_no_owner` (PROVEN): if no
  `G ∈ S` owns the column, the inserted interface at `c` is the reference. No premise is added to a source
  statement: these are proof steps of the independent-insertion argument of the proof of Lemma 3.24 [`lem:interface-components`].
-/
