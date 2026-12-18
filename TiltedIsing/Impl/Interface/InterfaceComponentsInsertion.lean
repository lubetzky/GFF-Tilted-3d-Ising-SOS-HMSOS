-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
public import TiltedIsing.Impl.Interface.IsolatedStageEnergy
public import TiltedIsing.Impl.Sos.CarriedInsertionSpec
public import TiltedIsing.Impl.Sos.SosPositiveGrouping
import TiltedIsing.Impl.Interface.ComponentColumnPreservation

/-! # Insertion of separate interface group histories

This module constructs the combined lower history from the lower components of separate proposed
groups, using the explicit SOS insertion specification. It then transports and combines their
third-stage states (the proof of Lemma 3.24 [`lem:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The flattened lower SOS components of separately supplied interface groups. -/
noncomputable def interfaceProposedLowerSosFamily {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    (Σ i, (historyOverlapGraph (G i).history.lower).ConnectedComponent) →
      SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ :=
  fun a => interfaceProposedLowerSosComponent (G a.1) a.2

/-- Pairwise separation of the flattened lower SOS components, inherited from the disjoint
whole-group footprints (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedLowerSosFamily_separated {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∀ a ∈ interfaceProposedLowerIndexFinset I G,
      ∀ b ∈ interfaceProposedLowerIndexFinset I G, a ≠ b →
        Disjoint
          (sosIndependentHistoryComponentFootprint
            (interfaceProposedLowerSosFamily I G a))
          (sosIndependentHistoryComponentFootprint
            (interfaceProposedLowerSosFamily I G b)) := by
  exact interfaceProposedLowerSosComponents_pairwiseDisjoint I G hgroups

/-- The explicit lower history obtained by inserting all lower SOS components from the proposed
groups. -/
noncomputable def interfaceProposedLowerInsertedHistory {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    twoStepHistory n Θ₁ Θ₂ φ hφ :=
  sosIndependentInsertedHistory (interfaceProposedLowerIndexFinset I G)
    (interfaceProposedLowerSosFamily I G)
    (interfaceProposedLowerSosFamily_separated I G hgroups)

/-- The concrete combined lower history exposes its actual outer union, intermediate, rebased
inner union, final patch, and additive lower excess. -/
theorem interfaceProposedLowerInsertedHistory_spec {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))):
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
    let h := interfaceProposedLowerInsertedHistory I G hgroups
    h.outerDefects = sosIndependentOuterFamily J X ∧
      h.intermediate = H ∧ HEq h.innerDefects K ∧
      h.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1 H K hK ∧
      twoStepHistory.excess h = ∑ a ∈ J,
        (sosIndependentHistoryComponentHistory (X a)).excess := by
  classical
  dsimp only
  exact sosIndependentInsertedHistory_spec
    (interfaceProposedLowerIndexFinset I G)
    (interfaceProposedLowerSosFamily I G)
    (interfaceProposedLowerSosFamily_separated I G hgroups)

/-- A lower history from a different proposed group agrees with the common reference on every
column in a third-stage defect's two-square neighborhood. The shared horizontal reference face
would otherwise belong to both disjoint assigned group footprints
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedGroup_externalLowerColumn_eq_reference
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (d : ↥(G i).history.verticalDefects) (z : Square)
    (hz : z ∈ nbhd2 (axisSupportLift 2 d.val.support)) :
    ∀ k : ℤ,
      (G j).history.lower.intermediate (z.1, z.2, k) = φ.1 (z.1, z.2, k) ∧
      (G j).history.lower.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
  classical
  let hᵢ := (G i).history.lower
  let Fᵢ := (G i).history.verticalDefects
  let hⱼ := (G j).history.lower
  let Fⱼ := (G j).history.verticalDefects
  let δ : ↥Fᵢ := d
  have htarget : columnReferenceFace φ.1 z ∈
      interfaceBaseAssignedFootprint hᵢ Fᵢ (Sum.inr δ) :=
    interfaceBaseAssignedFootprint_columnFace hᵢ Fᵢ δ z hz
  have htargetGroup : columnReferenceFace φ.1 z ∈ interfaceProposedGroupFootprint (G i) :=
    interfaceProposedGroup_verticalFootprint_subset (G i) δ htarget
  have hnoChange (e : HistoryDefect hⱼ) : ¬ historyDefectChangesColumn hⱼ z e := by
    intro he
    have hface := historyDefectChangesColumn_face_mem hⱼ z e he
    have hcomponent := historyAssignedFootprint_subset_component hⱼ e hface
    have hotherGroup : columnReferenceFace φ.1 z ∈ interfaceProposedGroupFootprint (G j) :=
      interfaceProposedGroup_lowerFootprint_subset (G j)
        ((historyOverlapGraph hⱼ).connectedComponentMk e) hcomponent
    exact (Set.disjoint_left.mp (hgroups i hi j hj hij) htargetGroup) hotherGroup
  have hint (k : ℤ) : hⱼ.intermediate (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
    by_contra hne
    rw [hⱼ.intermediateIsPatch] at hne
    obtain ⟨a, ha, hneq⟩ := patch_changed_spin_member hⱼ.outerDefects
      hⱼ.outerSeparated (z.1, z.2, k) hne
    exact hnoChange (Sum.inl ⟨a, ha⟩) ⟨k, hneq⟩
  have hfinal (k : ℤ) : hⱼ.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
    by_contra hne
    by_cases hinter : hⱼ.intermediate (z.1, z.2, k) =
        φ.1 (z.1, z.2, k)
    · have hpatchne : hⱼ.finalSurface (z.1, z.2, k) ≠
          hⱼ.intermediate (z.1, z.2, k) := by
        intro heq
        exact hne (heq.trans hinter)
      rw [hⱼ.finalIsPatch] at hpatchne
      obtain ⟨g, hg, hneq⟩ := patch_changed_spin_member hⱼ.innerDefects
        hⱼ.innerSeparated (z.1, z.2, k) hpatchne
      exact hnoChange (Sum.inr ⟨g, hg⟩) ⟨k, hneq⟩
    · exact hinter (hint k)
  intro k
  exact ⟨hint k, hfinal k⟩

/-- Outer defects of all lower components in one proposed group recover that group's whole outer
family. The `everyMemberBelongs` field is what ensures every original defect is retained. -/
noncomputable def interfaceProposedGroupLowerOuterFamily
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) :=
  (interfaceProposedLowerComponentFinset G).biUnion fun C =>
    (sosIndependentHistoryComponentHistory (interfaceProposedLowerSosComponent G C)).outerDefects

/-- The flattened lower-component outer family is the original group outer family. -/
theorem interfaceProposedGroupLowerOuterFamily_eq
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceProposedGroupLowerOuterFamily G = G.history.lower.outerDefects := by
  classical
  ext d
  constructor
  · intro hd
    rcases Finset.mem_biUnion.mp hd with ⟨C, _, hC⟩
    exact (Finset.mem_filter.mp hC).1
  · intro hd
    let a : HistoryOuterDefect G.history.lower := ⟨d, hd⟩
    let C := (historyOverlapGraph G.history.lower).connectedComponentMk (Sum.inl a)
    have hC : C ∈ interfaceProposedLowerComponentFinset G := by
      letI : Fintype (HistoryDefect G.history.lower) := Fintype.ofFinite _
      unfold interfaceProposedLowerComponentFinset
      apply Finset.mem_image.mpr
      exact ⟨Sum.inl a, Finset.mem_univ _, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨C, hC, ?_⟩
    have hselected : d ∈ sosSelectedOuterSubfamily G.history.lower (fun D => D = C) := by
      apply Finset.mem_filter.mpr
      refine ⟨hd, ⟨hd, ?_⟩⟩
      rfl
    simpa [C, a, interfaceProposedLowerSosComponent,
      sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using hselected

/-- The explicit combined lower history uses every outer state from the separately proposed
groups exactly once (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedLowerInsertedHistory_outer_eq
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    (interfaceProposedLowerInsertedHistory I G hgroups).outerDefects =
      I.biUnion fun i => (G i).history.lower.outerDefects := by
  classical
  let J := interfaceProposedLowerIndexFinset I G
  let X := interfaceProposedLowerSosFamily I G
  change (sosIndependentOuterFamily J X) = _
  ext d
  constructor
  · intro hd
    rcases Finset.mem_biUnion.mp hd with ⟨a, haJ, hda⟩
    rcases Finset.mem_sigma.mp haJ with ⟨hi, hC⟩
    have hgroup : d ∈ interfaceProposedGroupLowerOuterFamily (G a.1) :=
      Finset.mem_biUnion.mpr ⟨a.2, hC, by
        simpa [X, interfaceProposedLowerSosFamily,
          interfaceProposedLowerSosComponent] using hda⟩
    rw [interfaceProposedGroupLowerOuterFamily_eq] at hgroup
    exact Finset.mem_biUnion.mpr ⟨a.1, hi, hgroup⟩
  · intro hd
    rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
    have hgroup : d ∈ interfaceProposedGroupLowerOuterFamily (G i) := by
      rw [interfaceProposedGroupLowerOuterFamily_eq]
      exact hdi
    rcases Finset.mem_biUnion.mp hgroup with ⟨C, hC, hdc⟩
    let a : Σ j, (historyOverlapGraph (G j).history.lower).ConnectedComponent :=
      ⟨i, C⟩
    have haJ : a ∈ J := by
      simp only [J, interfaceProposedLowerIndexFinset, Finset.mem_sigma]
      exact ⟨hi, hC⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨a, haJ, ?_⟩
    simpa [X, interfaceProposedLowerSosFamily,
      interfaceProposedLowerSosComponent] using hdc

/-- The combined lower intermediate agrees with each proposed group's intermediate on every
column in one of that group's vertical defect neighborhoods. Other groups' lower outer states
are unchanged there because their assigned footprints are disjoint
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedLowerInsertedHistory_intermediate_local
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    {i : ι} (hi : i ∈ I)
    (d : ↥(G i).history.verticalDefects) (z : Square)
    (hz : z ∈ nbhd2 (axisSupportLift 2 d.val.support)) (k : ℤ) :
    (interfaceProposedLowerInsertedHistory I G hgroups).intermediate
        (z.1, z.2, k) = (G i).history.lower.intermediate (z.1, z.2, k) := by
  classical
  let hLower := interfaceProposedLowerInsertedHistory I G hgroups
  let F := hLower.outerDefects
  let Fi := (G i).history.lower.outerDefects
  have hFeq : F = I.biUnion fun j => (G j).history.lower.outerDefects :=
    interfaceProposedLowerInsertedHistory_outer_eq I G hgroups
  have hFisub : Fi ⊆ F := by
    rw [hFeq]
    intro e he
    exact Finset.mem_biUnion.mpr ⟨i, hi, he⟩
  have hkeep : ∀ e ∈ F,
      e.configuration (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) → e ∈ Fi := by
    intro e he hchange
    rw [hFeq] at he
    rcases Finset.mem_biUnion.mp he with ⟨j, hj, hje⟩
    by_cases hji : j = i
    · simpa [hji] using hje
    · have hlocal := interfaceProposedGroup_externalLowerColumn_eq_reference
        I G hgroups hi hj (Ne.symm hji) d z hz
      have hpatch :
          (G j).history.lower.intermediate (z.1, z.2, k) ≠
            φ.1 (z.1, z.2, k) := by
        rw [(G j).history.lower.intermediateIsPatch]
        exact patch_changed_spin_of_member
          (G j).history.lower.outerDefects
          (G j).history.lower.outerSeparated e hje _ hchange
      exact False.elim (hpatch ((hlocal k).1))
  have hcombine := combineAxisDefectSubfamily_eq_of_changesRetained
    F Fi hLower.outerSeparated (G i).history.lower.outerSeparated hFisub
    (z.1, z.2, k) hkeep
  calc
    hLower.intermediate (z.1, z.2, k) =
        combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F hLower.outerSeparated
          (z.1, z.2, k) := by rw [hLower.intermediateIsPatch]
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 Fi
          (G i).history.lower.outerSeparated (z.1, z.2, k) := hcombine.symm
    _ = (G i).history.lower.intermediate (z.1, z.2, k) := by
      rw [(G i).history.lower.intermediateIsPatch]

private theorem interfaceProposedLowerRebasedDefect_eq_on_support
    {ι : Type*} (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (J : Finset (Σ i, (historyOverlapGraph (G i).history.lower).ConnectedComponent))
    (X : (Σ i, (historyOverlapGraph (G i).history.lower).ConnectedComponent) →
      SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
      Disjoint (sosIndependentHistoryComponentFootprint (X a))
        (sosIndependentHistoryComponentFootprint (X b)))
    (hHperiodic : ∃ M : ℕ, sosIndependentIntermediate J X hdisj ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate J X hdisj))
    (a : SosIndependentInnerIndex J X) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ axisSupportLift 1 a.2.val.support) :
    (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a).configuration c =
      a.2.val.configuration c := by
  change rebaseAxisDefectPatch {a.2.val}
      (sosPositiveLocality_singletonSeparated a.2.val)
      (sosIndependentIntermediate J X hdisj) c = a.2.val.configuration c
  exact carried_rebase_singleton_eq_on_support a.2.val
    (sosPositiveLocality_singletonSeparated a.2.val) c hc

/-- Each inner state in the flattened inserted family descends from an actual lower defect of
the proposed group whose lower component supplies its local state. -/
theorem interfaceProposedLowerInsertedIndex_raw
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (J : Finset (Σ i, (historyOverlapGraph (G i).history.lower).ConnectedComponent))
    (hJ : J = interfaceProposedLowerIndexFinset I G)
    (hdisj : ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
      Disjoint (sosIndependentHistoryComponentFootprint
        (interfaceProposedLowerSosFamily I G a))
        (sosIndependentHistoryComponentFootprint
          (interfaceProposedLowerSosFamily I G b)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate J (interfaceProposedLowerSosFamily I G) hdisj ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface
      (sosIndependentIntermediate J (interfaceProposedLowerSosFamily I G) hdisj))
    (a : SosIndependentInnerIndex J (interfaceProposedLowerSosFamily I G))
    (ha : a.1.val ∈ J) :
    ∃ j ∈ I, ∃ d : HistoryInnerDefect (G j).history.lower,
      (sosIndependentRebasedInnerDefect J (interfaceProposedLowerSosFamily I G)
        hdisj hHperiodic hHmsos a).support =
        d.val.support ∧
      (∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
        (sosIndependentRebasedInnerDefect J (interfaceProposedLowerSosFamily I G)
          hdisj hHperiodic hHmsos a).configuration c = d.val.configuration c) ∧
      (∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
        sosIndependentIntermediate J (interfaceProposedLowerSosFamily I G) hdisj c =
          (G j).history.lower.intermediate c) := by
  classical
  have ha' : a.1.val ∈ interfaceProposedLowerIndexFinset I G := by
    simpa [hJ] using ha
  rcases Finset.mem_sigma.mp ha' with ⟨hj, hC⟩
  let a₀ := a
  rcases a with ⟨⟨⟨j, C⟩, haJ⟩, g⟩
  have hj' : j ∈ I := by simpa using hj
  have hC' : C ∈ interfaceProposedLowerComponentFinset (G j) := by
    simpa using hC
  let h₀ := (G j).history.lower
  let keep : (historyOverlapGraph h₀).ConnectedComponent → Prop := fun D => D = C
  have hgmem : g.val ∈ sosSelectedRebasedInnerFamily h₀ keep := by
    change g.val ∈ (sosIndependentHistoryComponentHistory
      (interfaceProposedLowerSosComponent (G j) C)).innerDefects
    exact g.property
  rcases Finset.mem_image.mp hgmem with ⟨b, -, hbg⟩
  refine ⟨j, hj, b.1, ?_, ?_, ?_⟩
  · have hs := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h₀ keep) => d.support)
      hbg
    simpa [sosSelectedInnerRebaseIndex_support] using
      (sosIndependentRebasedInnerDefect_support J
        (interfaceProposedLowerSosFamily I G) hdisj hHperiodic hHmsos a₀).trans hs.symm
  · intro c hc
    have hs := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h₀ keep) => d.support)
      hbg
    have hsuppRaw : a₀.2.val.support = b.1.val.support := by
      simpa [sosSelectedInnerRebaseIndex_support] using hs.symm
    have hcA : axisPlanePoint 1 c ∈ axisSupportLift 1 a₀.2.val.support := by
      rw [hsuppRaw]
      exact hc
    have hGlobal := interfaceProposedLowerRebasedDefect_eq_on_support
      G J (interfaceProposedLowerSosFamily I G) hdisj hHperiodic hHmsos a₀ c hcA
    have hSelected := sosSelectedInnerRebaseIndex_eq_on_support h₀ keep b c hc
    exact (calc
      (sosIndependentRebasedInnerDefect J (interfaceProposedLowerSosFamily I G)
          hdisj hHperiodic hHmsos a₀).configuration c =
          b.1.val.configuration c := by rw [hGlobal, ← hbg]; exact hSelected)
  · intro c hc
    have hs := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h₀ keep) => d.support)
      hbg
    have hgsupport : g.val.support = b.1.val.support := by
      simpa [sosSelectedInnerRebaseIndex_support] using hs.symm
    have hcG : axisPlanePoint 1 c ∈ axisSupportLift 1 g.val.support := by
      rw [hgsupport]
      exact hc
    have hcNbG : axisPlanePoint 1 c ∈
        nbhd2 (axisSupportLift 1 g.val.support) :=
      mem_nbhd2_of_sqStarDist_le hcG (by simp [sqStarDist_eq_supDist])
    have hjointLocal := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
      J (interfaceProposedLowerSosFamily I G) hdisj ⟨j, C⟩ haJ g c hcNbG
    have hcNbB : axisPlanePoint 1 c ∈
        nbhd2 (axisSupportLift 1 b.1.val.support) := by
      simpa [hgsupport] using hcNbG
    have hselectedLocal := sosSelectedIntermediate_eq_on_retainedInnerNeighborhood
      h₀ keep b.1 b.2 c hcNbB
    exact (calc
      sosIndependentIntermediate J (interfaceProposedLowerSosFamily I G) hdisj c =
          (sosIndependentHistoryComponentHistory
            (interfaceProposedLowerSosComponent (G j) C)).intermediate c := hjointLocal
      _ = sosSelectedIntermediate h₀ keep c := rfl
      _ = h₀.intermediate c := hselectedLocal)

/-- Every original lower inner defect from a proposed group occurs in the explicit inserted
family after the two support-preserving rebases (first to its lower component, then to the joint
intermediate). -/
theorem interfaceProposedLowerRaw_insertedIndex
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : ι) (hi : i ∈ I)
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate (interfaceProposedLowerIndexFinset I G)
        (interfaceProposedLowerSosFamily I G)
        (interfaceProposedLowerSosFamily_separated I G hgroups) ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface
      (sosIndependentIntermediate (interfaceProposedLowerIndexFinset I G)
        (interfaceProposedLowerSosFamily I G)
        (interfaceProposedLowerSosFamily_separated I G hgroups)))
    (d : HistoryInnerDefect (G i).history.lower) :
    ∃ a : SosIndependentInnerIndex (interfaceProposedLowerIndexFinset I G)
        (interfaceProposedLowerSosFamily I G),
      a.1.val ∈ interfaceProposedLowerIndexFinset I G ∧
      (sosIndependentRebasedInnerDefect (interfaceProposedLowerIndexFinset I G)
        (interfaceProposedLowerSosFamily I G)
        (interfaceProposedLowerSosFamily_separated I G hgroups)
        hHperiodic hHmsos a).support = d.val.support ∧
      ∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
        (sosIndependentRebasedInnerDefect (interfaceProposedLowerIndexFinset I G)
          (interfaceProposedLowerSosFamily I G)
          (interfaceProposedLowerSosFamily_separated I G hgroups)
          hHperiodic hHmsos a).configuration c = d.val.configuration c := by
  classical
  let h₀ := (G i).history.lower
  let C := (historyOverlapGraph h₀).connectedComponentMk (Sum.inr d)
  let keep : (historyOverlapGraph h₀).ConnectedComponent → Prop := fun D => D = C
  let base : Σ j, (historyOverlapGraph (G j).history.lower).ConnectedComponent := ⟨i, C⟩
  have hCmem : C ∈ interfaceProposedLowerComponentFinset (G i) := by
    letI : Fintype (HistoryDefect h₀) := Fintype.ofFinite _
    unfold interfaceProposedLowerComponentFinset
    apply Finset.mem_image.mpr
    exact ⟨Sum.inr d, Finset.mem_univ _, rfl⟩
  have hbaseMem : base ∈ interfaceProposedLowerIndexFinset I G := by
    simp [base, interfaceProposedLowerIndexFinset, hi, hCmem]
  have hraw : d.val ∈ sosSelectedInnerSubfamily h₀ keep := by
    apply (sosSelectedInnerIndex_val_mem_iff h₀ keep d.val).2
    refine ⟨⟨d, ?_⟩, rfl⟩
    simp [keep, C]
  rcases (sosSelectedInnerIndex_val_mem_iff h₀ keep d.val).1 hraw with ⟨b, hbEq⟩
  let eC := sosSelectedInnerRebaseIndex h₀ keep b
  have hsourceSupport : b.1.val.support = d.val.support := by
    exact congrArg (fun q : AxisTorusDefect n Θ₁ Θ₂ 1 h₀.intermediate => q.support) hbEq
  have heCSupport : eC.support = d.val.support := by
    change (sosSelectedInnerRebaseIndex h₀ keep b).support = d.val.support
    rw [sosSelectedInnerRebaseIndex_support]
    exact hsourceSupport
  have heCmem : eC ∈ (sosIndependentHistoryComponentHistory
      (interfaceProposedLowerSosComponent (G i) C)).innerDefects := by
    change eC ∈ sosSelectedRebasedInnerFamily h₀ keep
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  let gC : HistoryInnerDefect
      (sosIndependentHistoryComponentHistory
        (interfaceProposedLowerSosComponent (G i) C)) := ⟨eC, heCmem⟩
  let a : SosIndependentInnerIndex (interfaceProposedLowerIndexFinset I G)
      (interfaceProposedLowerSosFamily I G) := ⟨⟨base, hbaseMem⟩, gC⟩
  refine ⟨a, hbaseMem, ?_, ?_⟩
  · calc
      (sosIndependentRebasedInnerDefect (interfaceProposedLowerIndexFinset I G)
          (interfaceProposedLowerSosFamily I G)
          (interfaceProposedLowerSosFamily_separated I G hgroups)
          hHperiodic hHmsos a).support = gC.val.support := by
            exact (sosIndependentRebasedInnerDefect_support
        (interfaceProposedLowerIndexFinset I G)
        (interfaceProposedLowerSosFamily I G)
        (interfaceProposedLowerSosFamily_separated I G hgroups)
        hHperiodic hHmsos a)
      _ = d.val.support := by simpa [gC, eC] using heCSupport
  · intro c hc
    have hglobalSupport : axisPlanePoint 1 c ∈ axisSupportLift 1 gC.val.support := by
      simpa [gC] using heCSupport.symm ▸ hc
    have hglobal := interfaceProposedLowerRebasedDefect_eq_on_support
      G (interfaceProposedLowerIndexFinset I G)
      (interfaceProposedLowerSosFamily I G)
      (interfaceProposedLowerSosFamily_separated I G hgroups)
      hHperiodic hHmsos a c hglobalSupport
    have hcB : axisPlanePoint 1 c ∈ axisSupportLift 1 b.1.val.support := by
      rw [hsourceSupport]
      exact hc
    have hselected := sosSelectedInnerRebaseIndex_eq_on_support h₀ keep b c hcB
    have hrawConfig : b.1.val.configuration c = d.val.configuration c := by
      exact congrArg (fun q : AxisTorusDefect n Θ₁ Θ₂ 1 h₀.intermediate => q.configuration c) hbEq
    exact hglobal.trans (hselected.trans hrawConfig)

/-- The explicit lower insertion agrees with each proposed group's full lower final surface on
the two-square neighborhood of every one of that group's third-stage states. This includes the
inner-stage changes: a foreign inserted inner defect changing such a column would put the same
reference face in both disjoint group footprints (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedLowerInsertedHistory_final_local
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    {i : ι} (hi : i ∈ I)
    (d : ↥(G i).history.verticalDefects) (z : Square)
    (hz : z ∈ nbhd2 (axisSupportLift 2 d.val.support)) (k : ℤ) :
    (interfaceProposedLowerInsertedHistory I G hgroups).finalSurface
        (z.1, z.2, k) =
      (G i).history.lower.finalSurface (z.1, z.2, k) := by
  classical
  let J := interfaceProposedLowerIndexFinset I G
  let X := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let H := sosIndependentIntermediate J X hdisj
  have houter := sosIndependentOuterFamily_intermediate J X hdisj
  dsimp only at houter
  let hHperiodic := Classical.choose houter
  have houterSpec := Classical.choose_spec houter
  let hHmsos := houterSpec.1
  let K := sosIndependentRebasedInnerFamily J X hdisj hHperiodic hHmsos
  let hK := sosIndependentRebasedInnerFamily_separated J X hdisj hHperiodic hHmsos
  let hLower := interfaceProposedLowerInsertedHistory I G hgroups
  let c : Cube := (z.1, z.2, k)
  have hfinalLower : hLower.finalSurface =
      combineAxisDefectFamily n Θ₁ Θ₂ 1 H K hK := by
    exact (interfaceProposedLowerInsertedHistory_spec I G hgroups).2.2.2.1
  have hlocalH : H c = (G i).history.lower.intermediate c :=
    interfaceProposedLowerInsertedHistory_intermediate_local
      I G hgroups hi d z hz k
  let hI := (G i).history.lower
  by_cases hjoint : hLower.finalSurface c = H c
  · have hgroup : hI.finalSurface c = hI.intermediate c := by
      by_contra hne
      rw [hI.finalIsPatch] at hne
      obtain ⟨r, hr, hrchange⟩ := patch_changed_spin_member hI.innerDefects
        hI.innerSeparated c hne
      let raw : HistoryInnerDefect hI := ⟨r, hr⟩
      have hrawSupport : axisPlanePoint 1 c ∈ axisSupportLift 1 r.support :=
        r.supportLiftEq ▸ axisDefectSupport_of_spin_ne 1 r.configuration hI.intermediate c hrchange
      obtain ⟨a, ha, hsupp, hcfg⟩ := interfaceProposedLowerRaw_insertedIndex
        I G hgroups i hi hHperiodic hHmsos raw
      have hglobalSupport : axisPlanePoint 1 c ∈ axisSupportLift 1
          (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a).support := by
        rw [hsupp]
        exact hrawSupport
      have heK : sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a ∈ K := by
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      have hglobalChange :
          (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a).configuration c ≠ H c := by
        rw [hcfg c hrawSupport]
        intro heq
        exact hrchange (by
          calc
            r.configuration c = H c := heq
            _ = hI.intermediate c := hlocalH)
      have hpatchChange : hLower.finalSurface c ≠ H c := by
        rw [hfinalLower]
        exact patch_changed_spin_of_member K hK
          (sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a)
          heK c hglobalChange
      exact hpatchChange hjoint
    calc
      hLower.finalSurface c = H c := hjoint
      _ = hI.intermediate c := hlocalH
      _ = hI.finalSurface c := hgroup.symm
  · have hpatchChange :
        combineAxisDefectFamily n Θ₁ Θ₂ 1 H K hK c ≠ H c := by
      rw [← hfinalLower]
      exact hjoint
    obtain ⟨e, heK, hechange⟩ := patch_changed_spin_member K hK c hpatchChange
    rcases Finset.mem_image.mp heK with ⟨a, -, hae⟩
    have heJoint := interfaceProposedLowerInsertedIndex_raw
      I G J rfl hdisj hHperiodic hHmsos a a.1.property
    obtain ⟨j, hj, raw, hsupp, hcfg, hjointRaw⟩ := heJoint
    let eA := sosIndependentRebasedInnerDefect J X hdisj hHperiodic hHmsos a
    have haeA : eA = e := by simpa [eA] using hae
    have hpointE : axisPlanePoint 1 c ∈ axisSupportLift 1 e.support :=
      e.supportLiftEq ▸ axisDefectSupport_of_spin_ne 1 e.configuration H c hechange
    have hpointA : axisPlanePoint 1 c ∈ axisSupportLift 1 eA.support := by
      rw [haeA]
      exact hpointE
    have hpointRaw : axisPlanePoint 1 c ∈ axisSupportLift 1 raw.val.support := by
      rw [← hsupp]
      exact hpointA
    have hcfgAt : e.configuration c = raw.val.configuration c := by
      calc
        e.configuration c = eA.configuration c := by
          exact (congrArg (fun q : AxisTorusDefect n Θ₁ Θ₂ 1 H => q.configuration c) haeA).symm
        _ = raw.val.configuration c := hcfg c hpointRaw
    by_cases hji : j = i
    · subst j
      have hrawChange : raw.val.configuration c ≠ hI.intermediate c := by
        intro heq
        apply hechange
        calc
          e.configuration c = raw.val.configuration c := hcfgAt
          _ = H c := heq.trans hlocalH.symm
      have hrawPoint : axisPlanePoint 1 c ∈ axisSupportLift 1 raw.val.support :=
        raw.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne 1 raw.val.configuration
          hI.intermediate c hrawChange
      have hgroupEq : hI.finalSurface c = raw.val.configuration c := by
        rw [hI.finalIsPatch]
        exact combineAxisDefectFamily_eq_on_support hI.innerDefects hI.innerSeparated
          raw.val raw.property c hrawPoint
      have hjointEq : hLower.finalSurface c = e.configuration c := by
        rw [hfinalLower]
        exact combineAxisDefectFamily_eq_on_support K hK e heK c hpointE
      calc
        hLower.finalSurface c = e.configuration c := hjointEq
        _ = raw.val.configuration c := hcfgAt
        _ = hI.finalSurface c := hgroupEq.symm
    · have hHraw : H c = (G j).history.lower.intermediate c :=
        hjointRaw c hpointRaw
      have hrawChange : raw.val.configuration c ≠
          (G j).history.lower.intermediate c := by
        intro heq
        apply hechange
        calc
          e.configuration c = raw.val.configuration c := hcfgAt
          _ = (G j).history.lower.intermediate c := heq
          _ = H c := hHraw.symm
      have hfaceRaw := historyDefectChangesColumn_face_mem (G j).history.lower z
        (Sum.inr raw) ⟨k, hrawChange⟩
      have hfaceOther : columnReferenceFace φ.1 z ∈ interfaceProposedGroupFootprint (G j) :=
        interfaceProposedGroup_lowerFootprint_subset (G j)
          ((historyOverlapGraph (G j).history.lower).connectedComponentMk (Sum.inr raw))
          (historyAssignedFootprint_subset_component (G j).history.lower (Sum.inr raw) hfaceRaw)
      have hfaceI : columnReferenceFace φ.1 z ∈ interfaceProposedGroupFootprint (G i) :=
        interfaceProposedGroup_verticalFootprint_subset (G i) d
          (interfaceBaseAssignedFootprint_columnFace hI (G i).history.verticalDefects
            d z hz)
      have hij : i ≠ j := fun heq => hji heq.symm
      exact False.elim ((Set.disjoint_left.mp (hgroups i hi j hj hij) hfaceI) hfaceOther)

/-! The source neighborhood claim, now discharged for every proposed group and every one of its
third-stage states (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedInsertedLower_localAgreement
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∀ a : Σ i : {i // i ∈ I}, ↥(G i.1).history.verticalDefects, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c =
          (interfaceProposedLowerInsertedHistory I G hgroups).finalSurface c := by
  intro a c hc
  let z : Square := axisPlanePoint 2 c
  have hz : z ∈ nbhd2 (axisSupportLift 2 a.2.val.support) := by
    simpa [z] using hc
  have hfinal := interfaceProposedLowerInsertedHistory_final_local
    I G hgroups a.1.property a.2 z hz c.2.2
  simpa [z, axisPlanePoint] using hfinal.symm

/-- Touching quotient supports give a common reference face in their two assigned vertical
footprints. -/
private theorem interfaceProposedVerticalFootprints_inter_of_supportTouch
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (d : ↥(G i).history.verticalDefects) (e : ↥(G j).history.verticalDefects)
    {q r : AxisSquareTorus n Θ₁ Θ₂ 2}
    (hq : q ∈ d.val.support) (hr : r ∈ e.val.support) :
    q = r ∨ AxisQuotientSqStarAdj 2 q r →
      ∃ F : OrientedReferenceFace,
        F ∈ interfaceBaseAssignedFootprint (G i).history.lower
          (G i).history.verticalDefects (Sum.inr d) ∧
        F ∈ interfaceBaseAssignedFootprint (G j).history.lower
          (G j).history.verticalDefects (Sum.inr e) := by
  intro hcontact
  obtain ⟨x, hxD, hxE⟩ :
      ∃ x : Square,
        x ∈ nbhd2 (axisSupportLift 2 d.val.support) ∧
        x ∈ nbhd2 (axisSupportLift 2 e.val.support) := by
    rcases hcontact with heq | hadj
    · obtain ⟨x, hxq⟩ := QuotientAddGroup.mk_surjective q
      have hxD : x ∈ axisSupportLift 2 d.val.support := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.val.support
        rw [hxq]
        exact hq
      have hxE : x ∈ axisSupportLift 2 e.val.support := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ e.val.support
        rw [hxq, heq]
        exact hr
      exact ⟨x,
        mem_nbhd2_of_sqStarDist_le hxD (by simp [sqStarDist_eq_supDist]),
        mem_nbhd2_of_sqStarDist_le hxE (by simp [sqStarDist_eq_supDist])⟩
    · obtain ⟨x, y, hxq, hyr, hxy⟩ := hadj
      have hxD : x ∈ axisSupportLift 2 d.val.support := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.val.support
        rw [hxq]
        exact hq
      have hyE : y ∈ axisSupportLift 2 e.val.support := by
        change (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ e.val.support
        rw [hyr]
        exact hr
      have hdist : sqStarDist x y ≤ 2 := by
        rw [sqStarDist_eq_supDist, hxy.2]
        decide
      exact ⟨x,
        mem_nbhd2_of_sqStarDist_le hxD (by simp [sqStarDist_eq_supDist]),
        mem_nbhd2_of_sqStarDist_le hyE hdist⟩
  exact ⟨columnReferenceFace φ.1 x,
    interfaceBaseAssignedFootprint_columnFace (G i).history.lower
      (G i).history.verticalDefects d x hxD,
    interfaceBaseAssignedFootprint_columnFace (G j).history.lower
      (G j).history.verticalDefects e x hxE⟩

/-- Vertical supports from different proposed groups cannot overlap or be star-adjacent. Such a
contact makes a common reference column face lie in both assigned group footprints
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedGroups_verticalSupports_separated
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (d : ↥(G i).history.verticalDefects) (e : ↥(G j).history.verticalDefects)
    {q r : AxisSquareTorus n Θ₁ Θ₂ 2}
    (hq : q ∈ d.val.support) (hr : r ∈ e.val.support) :
    ¬ (q = r ∨ AxisQuotientSqStarAdj 2 q r) := by
  intro htouch
  obtain ⟨F, hFi, hFj⟩ := interfaceProposedVerticalFootprints_inter_of_supportTouch
    I G hi hj d e hq hr htouch
  have hFi' : F ∈ interfaceProposedGroupFootprint (G i) :=
    interfaceProposedGroup_verticalFootprint_subset (G i) d hFi
  have hFj' : F ∈ interfaceProposedGroupFootprint (G j) :=
    interfaceProposedGroup_verticalFootprint_subset (G j) e hFj
  exact (Set.disjoint_left.mp (hgroups i hi j hj hij) hFi') hFj'

/-- Rebase one proposed vertical state over a new combined lower history, provided its old and
new lower references agree on the defect's two-square neighborhood. This is a named conditional
transport helper; the source insertion theorem must discharge its local-agreement premise. -/
noncomputable def interfaceProposedRebasedVerticalDefect_of_localAgreement
    (hNew : twoStepHistory n Θ₁ Θ₂ φ hφ)
    {old : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 2 old)
    (hLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
        old c = hNew.finalSurface c) :
    AxisTorusDefect n Θ₁ Θ₂ 2 hNew.finalSurface := by
  classical
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨hNew.finalSurface, hNew.finalPeriodic⟩
  have hfix : tetris 2 τ.1 = τ.1 :=
    axisConfigTetris_eq_self_of_antitone 2 τ.property.choose τ.1
      τ.property.choose_spec hNew.finalSos
  let hNewHeight := interfaceLowerHistoryReference hNew
  have hHeightSpin : sosSpin hNewHeight.1 = τ.1 :=
    interfaceLowerHistoryReference_spin hNew
  have hNewConfig : ∃ M : ℕ,
      sosSpin hNewHeight.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    refine ⟨τ.property.choose, ?_⟩
    simpa [hHeightSpin] using τ.property.choose_spec
  have hLocalSpin : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
        old c = sosSpin hNewHeight.1 c := by
    intro c hc
    rw [hHeightSpin]
    exact hLocal c hc
  have hadm : ∃ M : ℕ,
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 old))
          (sosPositiveLocality_singletonSeparated d) τ.1 ∈
        TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 old))
          (sosPositiveLocality_singletonSeparated d) τ.1) := by
    obtain ⟨M, hcfg, hbubble⟩ := interfaceRebaseVerticalDefect_admissible
      (hNew := hNewHeight.1) old d hNewConfig hLocalSpin
    exact ⟨M, by simpa [hHeightSpin] using hcfg,
      by simpa [hHeightSpin] using hbubble⟩
  have hSupportLocal : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.support →
        old c = τ.1 c := by
    intro c hc
    have hcSupport : axisPlanePoint 2 c ∈ axisSupportLift 2 d.support := by
      change (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.support
      exact hc
    apply hLocal
    exact mem_nbhd2_of_sqStarDist_le hcSupport (by simp [sqStarDist_eq_supDist])
  exact sosPositiveLocality_rebaseDefect d τ hfix hSupportLocal hadm

/-- Finite index of every proposed group's vertical state, retaining the group label. -/
abbrev InterfaceProposedVerticalIndex {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :=
  Σ i : {i // i ∈ I}, ↥(G i.1).history.verticalDefects

/-- Rebase all proposed vertical states over the explicit combined lower history. The only
argument of this constructor is local reference agreement; the independent-insertion proof must
derive that agreement from the disjoint group footprints. -/
noncomputable def interfaceProposedRebasedVerticalFamily_of_localAgreement
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hLower : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = hLower.finalSurface c) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2 hLower.finalSurface) := by
  classical
  exact Finset.univ.image fun a =>
    interfaceProposedRebasedVerticalDefect_of_localAgreement hLower a.2.val
      (hLocal a)

@[simp] theorem interfaceProposedRebasedVerticalDefect_of_localAgreement_support
    (hLower : twoStepHistory n Θ₁ Θ₂ φ hφ)
    {old : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 2 old)
    (hLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
        old c = hLower.finalSurface c) :
    (interfaceProposedRebasedVerticalDefect_of_localAgreement hLower d hLocal).support =
      d.support := by
  unfold interfaceProposedRebasedVerticalDefect_of_localAgreement
  simp only [sosPositiveLocality_rebaseDefect]

/-- Local reference transport preserves the nonempty support of each vertical state. -/
theorem interfaceProposedRebasedVerticalFamily_nonempty_of_localAgreement
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hLower : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = hLower.finalSurface c) :
    ∀ d ∈ interfaceProposedRebasedVerticalFamily_of_localAgreement I G hLower hLocal,
      d.support.Nonempty := by
  classical
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
  rw [interfaceProposedRebasedVerticalDefect_of_localAgreement_support]
  exact (G a.1.1).history.verticalNonempty a.2.val a.2.property

/-- Rebasing preserves support separation within groups; across groups, a contact would put one
reference face in both disjoint assigned group footprints (the proof of Lemma 3.24 [`lem:interface-components`]).
-/
theorem interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (hLower : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = hLower.finalSurface c) :
    AxisDefectFamilySeparated
      (interfaceProposedRebasedVerticalFamily_of_localAgreement I G hLower hLocal) := by
  classical
  intro d hd e he hne q hq r hr htouch
  rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
  have hqOld : q ∈ a.2.val.support := by
    simpa using hq
  have hrOld : r ∈ b.2.val.support := by
    simpa using hr
  by_cases hsame : a.1 = b.1
  · cases a with
    | mk ai ad =>
      cases b with
      | mk bi bd =>
        have hindex : ai = bi := hsame
        subst bi
        have hdef : ad.val ≠ bd.val := by
          intro heq
          have hidx : (⟨ai, ad⟩ : InterfaceProposedVerticalIndex I G) =
              ⟨ai, bd⟩ := by
            apply Sigma.ext
            · rfl
            · exact heq_of_eq (Subtype.ext heq)
          have hout := congrArg
            (fun x : InterfaceProposedVerticalIndex I G =>
              interfaceProposedRebasedVerticalDefect_of_localAgreement hLower
                x.2.val (hLocal x)) hidx
          exact hne hout
        exact (G ai.1).history.verticalSeparated ad.val ad.property
          bd.val bd.property hdef q hqOld r hrOld htouch
  · have hval : a.1.1 ≠ b.1.1 := by
      intro heq
      exact hsame (Subtype.ext heq)
    exact interfaceProposedGroups_verticalSupports_separated
      I G hgroups a.1.property b.1.property hval a.2 b.2
      hqOld hrOld htouch

/-- Assemble the independently rebased vertical states over the explicit lower history once the
source local-reference clause has been proved. This is a conditional construction helper; the
node theorem below must derive its local-agreement input from `hgroups`
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceProposedCompleteHistory_of_localAgreement
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (hLower : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = hLower.finalSurface c) :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ := by
  classical
  let F := interfaceProposedRebasedVerticalFamily_of_localAgreement I G hLower hLocal
  let hF := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
    I G hgroups hLower hLocal
  let output := combineAxisDefectFamily n Θ₁ Θ₂ 2 hLower.finalSurface F hF
  let ref : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨hLower.finalSurface, hLower.finalPeriodic⟩
  let M := hLower.finalPeriodic.choose
  have hcarrier : hLower.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    hLower.finalPeriodic.choose_spec
  have hfix : tetris 2 hLower.finalSurface = hLower.finalSurface :=
    axisConfigTetris_eq_self_of_antitone 2 M hLower.finalSurface hcarrier hLower.finalSos
  let h := axisConfigQuotientPeriodicHeight 2 M hLower.finalSurface hcarrier
  have href : axisRotatedConfig 2 hLower.finalSurface = sosSpin h.1 := by
    simpa [h, axisConfigQuotientPeriodicHeight] using
      axisRotatedConfig_eq_sosSpin_axisConfigHeight 2 M hLower.finalSurface hcarrier
        hLower.finalSos
  let e : Fin F.card ≃ {d // d ∈ F} :=
    (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin {d // d ∈ F}).symm
  have hheight : ∀ d ∈ F, axisQuotientHeight d = h.1 := by
    intro d hd
    rw [axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage
      d M hcarrier hfix]
    rfl
  have hpre := axisDefectFamily_quotientPreimagesOnReference F
    (interfaceProposedRebasedVerticalFamily_nonempty_of_localAgreement I G hLower hLocal)
    hF e h hheight href
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let states : Fin F.card → Cube → Bool :=
    fun j => axisRotatedConfig 2 (e j).1.configuration
  have hgas : AdmissibleOneStep (combineQuotientPatches Q h D states) :=
    (interfaceVerticalGas Q h).1 F.card D states hpre.2.2.1
      (fun j => hpre.2.2.2.1 j) |>.2.1
  have hrotated : AdmissibleOneStep (axisRotatedConfig 2 output) := by
    rw [hpre.2.2.2.2.2]
    exact hgas
  have hAdmissible : AdmissibleOneStep output := by
    have hrotate (σ : Cube → Bool) : axisRotatedConfig 2 σ = σ := by
      funext c
      rfl
    simpa only [hrotate] using hrotated
  have hnoBubble : PlaneNoBubble output :=
    (admissibleOneStep_iff_planeNoBubble _).mp hAdmissible |>.1
  have houtputPatch :
      rebaseAxisDefectPatch F hF hLower.finalSurface = output := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq F hF hLower.finalSurface c rfl
  have hperiodic : ∃ M' : ℕ,
      output ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M' := by
    rw [← houtputPatch]
    exact rebaseAxisDefectPatch_periodic F hF ref
  have hTetris : tetris 2 output = hLower.finalSurface := by
    have h := combineAxisDefectFamily_tetrisImage 2 ref F hF hfix (by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
      exact (interfaceProposedRebasedVerticalDefect_of_localAgreement
        hLower a.2.val (hLocal a)).tetrisImage)
    simpa [output, ref] using h
  exact
    { lower := hLower
      verticalDefects := F
      verticalNonempty := interfaceProposedRebasedVerticalFamily_nonempty_of_localAgreement
        I G hLower hLocal
      verticalSeparated := hF
      interface := output
      interfaceAdmissible := hperiodic.imp fun M' hcfg =>
        ⟨hcfg, interfacePlaneNoBubble_to_isBubbleFree hcfg hnoBubble⟩
      interfaceIsPatch := rfl
      verticalTetris := hTetris }

/-- The history selected by one lower overlap component has exactly its allocated SOS component
excess (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedLowerComponentHistory_excess
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (sosIndependentHistoryComponentHistory
      (⟨h, C⟩ : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)).excess =
        sosComponentTotalExcess h C := by
  classical
  let keep : (historyOverlapGraph h).ConnectedComponent → Prop := fun D => D = C
  let hC : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ := ⟨h, C⟩
  have hOuter := sum_filter_subtype_selection h.outerDefects
    (fun a => keep ((historyOverlapGraph h).connectedComponentMk (Sum.inl a)))
    (fun a => (TiltedIsing.isingEnergy n a.configuration : ℝ) -
      TiltedIsing.isingEnergy n φ.1)
  have hInner := sum_filter_subtype_selection h.innerDefects
    (fun g => keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g)))
    (fun g => (TiltedIsing.isingEnergy n g.configuration : ℝ) -
      TiltedIsing.isingEnergy n h.intermediate)
  have hSelected : (sosIndependentHistoryComponentHistory hC).excess =
      (∑ d ∈ sosSelectedOuterSubfamily h keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n φ.1)) +
      ∑ d ∈ sosSelectedInnerSubfamily h keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n h.intermediate) := by
    rcases sosCarriedDeletion h keep with
      ⟨h', _, hintermediate, _, hfinal, _, hExcess⟩
    have hsameExcess : h'.excess =
        (sosIndependentHistoryComponentHistory hC).excess := by
      have hSelectedInter :
          (sosIndependentHistoryComponentHistory hC).intermediate =
            sosSelectedIntermediate h keep := rfl
      have hSelectedFinal :
          (sosIndependentHistoryComponentHistory hC).finalSurface =
            sosSelectedFinal h keep := by
        change combineAxisDefectFamily n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)
          (sosSelectedRebasedInnerFamily h keep)
          (sosSelectedRebasedInnerFamily_separated h keep) = sosSelectedFinal h keep
        exact sosSelectedRebasedInnerFamily_patch_eq h keep
      change (TiltedIsing.isingEnergy n h'.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1 +
        ((TiltedIsing.isingEnergy n h'.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n h'.intermediate) = _
      rw [hintermediate, hfinal]
      change (TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) : ℝ) -
          TiltedIsing.isingEnergy n φ.1 +
        ((TiltedIsing.isingEnergy n (sosSelectedFinal h keep) : ℝ) -
          TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep)) =
        ((TiltedIsing.isingEnergy n
            (sosIndependentHistoryComponentHistory hC).intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1) +
        ((TiltedIsing.isingEnergy n
            (sosIndependentHistoryComponentHistory hC).finalSurface : ℝ) -
          TiltedIsing.isingEnergy n
            (sosIndependentHistoryComponentHistory hC).intermediate)
      rw [hSelectedInter, hSelectedFinal]
    exact hsameExcess.symm.trans hExcess
  rw [sosComponentTotalExcess_eq_historyComponentExcess]
  unfold historyComponentExcess
  rw [Fintype.sum_sum_type]
  unfold sosSelectedOuterSubfamily sosSelectedInnerSubfamily at hSelected
  rw [hOuter, hInner] at hSelected
  simp only [keep, ← SimpleGraph.ConnectedComponent.mem_supp_iff] at hSelected
  simpa [hC, historyDefectExcess, Sum.elim_inl, Sum.elim_inr] using hSelected

/-- Summing the selected lower histories over all lower components recovers the full lower excess.
-/
private theorem interfaceProposedLowerComponentHistories_excess_sum
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    (∑ C ∈ interfaceProposedLowerComponentFinset G,
      (sosIndependentHistoryComponentHistory
        (interfaceProposedLowerSosComponent G C)).excess) = G.history.lower.excess := by
  classical
  let h := G.history.lower
  have hcomponents : interfaceProposedLowerComponentFinset G = Finset.univ := by
    ext C
    unfold interfaceProposedLowerComponentFinset
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      rcases C.exists_rep with ⟨d, hd⟩
      exact ⟨d, hd⟩
  rw [hcomponents]
  calc
    (∑ C : (historyOverlapGraph h).ConnectedComponent,
        (sosIndependentHistoryComponentHistory
          (interfaceProposedLowerSosComponent G C)).excess) =
        ∑ C : (historyOverlapGraph h).ConnectedComponent,
          sosComponentTotalExcess h C := by
      apply Finset.sum_congr rfl
      intro C hC
      exact interfaceProposedLowerComponentHistory_excess h C
    _ = h.excess := by
      simpa [sosComponentTotalExcess_eq_historyComponentExcess] using
        sosPositiveHistory_excess_eq_sum_componentExcess h

/-- The exact third-stage energy of all rebased proposed states is the sum of the isolated
third-stage energies (the proof of Lemma 3.24 [`lem:interface-components`]). -/
private theorem interfaceProposedInsertedVerticalEnergy
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (hLower : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = hLower.finalSurface c) :
    ((TiltedIsing.isingEnergy n
        (combineAxisDefectFamily n Θ₁ Θ₂ 2 hLower.finalSurface
          (interfaceProposedRebasedVerticalFamily_of_localAgreement I G hLower hLocal)
          (interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
            I G hgroups hLower hLocal)) : ℝ) -
      TiltedIsing.isingEnergy n hLower.finalSurface) =
      ∑ i ∈ I,
        ((TiltedIsing.isingEnergy n (G i).history.interface : ℝ) -
          TiltedIsing.isingEnergy n (G i).history.lower.finalSurface) := by
  classical
  let F := interfaceProposedRebasedVerticalFamily_of_localAgreement I G hLower hLocal
  let hF := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
    I G hgroups hLower hLocal
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨hLower.finalSurface, hLower.finalPeriodic⟩
  let lift (a : InterfaceProposedVerticalIndex I G) :=
    interfaceProposedRebasedVerticalDefect_of_localAgreement hLower a.2.val (hLocal a)
  have hsupport (a : InterfaceProposedVerticalIndex I G) :
      (lift a).support = a.2.val.support := by
    exact interfaceProposedRebasedVerticalDefect_of_localAgreement_support
      hLower a.2.val (hLocal a)
  have hsingleEnergy (a : InterfaceProposedVerticalIndex I G) :
      (TiltedIsing.isingEnergy n (lift a).configuration : ℤ) -
          TiltedIsing.isingEnergy n hLower.finalSurface =
        (TiltedIsing.isingEnergy n a.2.val.configuration : ℤ) -
          TiltedIsing.isingEnergy n (G a.1.1).history.lower.finalSurface := by
    let d := a.2.val
    let τold : PeriodicTorusSurface n Θ₁ Θ₂ :=
      ⟨(G a.1.1).history.lower.finalSurface,
        (G a.1.1).history.lower.finalPeriodic⟩
    have henergy := rebaseAxisDefectPatch_energy_of_reference_eq τold τ
      ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 τold.1))
      (sosPositiveLocality_singletonSeparated d) (by
        intro e he b ht
        have heq : e = d := Finset.mem_singleton.mp he
        have ht' : axisPlanePoint 2 b.1 ∈ axisSupportLift 2 d.support ∨
            axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift 2 d.support := by
          simpa [heq] using ht
        have hn := axisBondColumns_mem_nbhd2 2 (axisSupportLift 2 d.support) b ht'
        have hfirst := hLocal a b.1 hn.1
        have hsecond := hLocal a (b.1 + TiltedIsing.unitVec b.2) hn.2
        exact ⟨hfirst.symm, hsecond.symm⟩)
    change (TiltedIsing.isingEnergy n
        (rebaseAxisDefectPatch ({d} : Finset
          (AxisTorusDefect n Θ₁ Θ₂ 2 τold.1))
          (sosPositiveLocality_singletonSeparated d) hLower.finalSurface) : ℤ) -
        TiltedIsing.isingEnergy n hLower.finalSurface = _
    simpa [d, τold, τ] using henergy
  have hjointInt := combineAxisDefectFamily_energy τ F hF
  have hjointReal := congrArg (fun z : ℤ => (z : ℝ)) hjointInt
  let groupLift (i : ↥I) (d : ↥(G i.1).history.verticalDefects) := lift ⟨i, d⟩
  let groupFamily (i : ↥I) := Finset.univ.image (groupLift i)
  have hFdecomp : F = Finset.univ.biUnion groupFamily := by
    ext d
    constructor
    · intro hd
      change d ∈ Finset.univ.image lift at hd
      rcases Finset.mem_image.mp hd with ⟨a, -, ha⟩
      rcases a with ⟨i, e⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, ha⟩⟩
    · intro hd
      rcases Finset.mem_biUnion.mp hd with ⟨i, -, hi⟩
      rcases Finset.mem_image.mp hi with ⟨e, -, he⟩
      exact Finset.mem_image.mpr ⟨⟨i, e⟩, Finset.mem_univ _, he⟩
  have hgroupPairwise : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (↥I)) : Set (↥I)) groupFamily := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro d hd he
    rcases Finset.mem_image.mp hd with ⟨d₀, -, hd₀⟩
    rcases Finset.mem_image.mp he with ⟨e₀, -, he₀⟩
    have heq : lift ⟨i, d₀⟩ = lift ⟨j, e₀⟩ := hd₀.trans he₀.symm
    have hsupp : d₀.val.support = e₀.val.support := by
      have hs := congrArg
        (fun q : AxisTorusDefect n Θ₁ Θ₂ 2 hLower.finalSurface => q.support) heq
      exact (hsupport ⟨i, d₀⟩).symm.trans (hs.trans (hsupport ⟨j, e₀⟩))
    have hindex : i.1 ≠ j.1 := by
      intro heq
      exact hij (Subtype.ext heq)
    obtain ⟨q, hq⟩ := (G i.1).history.verticalNonempty d₀.val d₀.property
    have hq' : q ∈ e₀.val.support := by rw [← hsupp]; exact hq
    exact interfaceProposedGroups_verticalSupports_separated
      I G hgroups i.property j.property hindex d₀ e₀ hq hq' (Or.inl rfl)
  have hinjGroup (i : ↥I) : Function.Injective (groupLift i) := by
    intro d e heq
    have hsupp : d.val.support = e.val.support := by
      have hs := congrArg
        (fun q : AxisTorusDefect n Θ₁ Θ₂ 2 hLower.finalSurface => q.support) heq
      exact (hsupport ⟨i, d⟩).symm.trans (hs.trans (hsupport ⟨i, e⟩))
    by_contra hde
    have hdeval : d.val ≠ e.val := by
      intro heq
      exact hde (Subtype.ext heq)
    obtain ⟨q, hq⟩ := (G i.1).history.verticalNonempty d.val d.property
    have hq' : q ∈ e.val.support := by rw [← hsupp]; exact hq
    exact (G i.1).history.verticalSeparated d.val d.property e.val e.property
      hdeval q hq q hq' (Or.inl rfl)
  have hgroupEnergy (i : ↥I) :
      (TiltedIsing.isingEnergy n (G i.1).history.interface : ℝ) -
          TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface =
        ∑ d ∈ (G i.1).history.verticalDefects,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface) := by
    let τᵢ : PeriodicTorusSurface n Θ₁ Θ₂ :=
      ⟨(G i.1).history.lower.finalSurface, (G i.1).history.lower.finalPeriodic⟩
    have hInt := combineAxisDefectFamily_energy τᵢ
      (G i.1).history.verticalDefects (G i.1).history.verticalSeparated
    have hInt' :
        (TiltedIsing.isingEnergy n (G i.1).history.interface : ℤ) -
            TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface =
          ∑ d ∈ (G i.1).history.verticalDefects,
            ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
              TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface) := by
      rw [(G i.1).history.interfaceIsPatch]
      simpa only [τᵢ] using hInt
    have hIntR := congrArg (fun z : ℤ => (z : ℝ)) hInt'
    simpa only [Int.cast_sub, Int.cast_sum, Int.cast_natCast] using hIntR
  have hfamilyEnergy (i : ↥I) :
      (∑ d ∈ groupFamily i,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n hLower.finalSurface)) =
        (TiltedIsing.isingEnergy n (G i.1).history.interface : ℝ) -
          TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface := by
    calc
      (∑ d ∈ groupFamily i,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n hLower.finalSurface)) =
        ∑ d : ↥(G i.1).history.verticalDefects,
          ((TiltedIsing.isingEnergy n (groupLift i d).configuration : ℝ) -
            TiltedIsing.isingEnergy n hLower.finalSurface) := by
          change (∑ d ∈ Finset.univ.image (groupLift i), _) = _
          rw [Finset.sum_image (by
            intro d hd e he hde
            exact hinjGroup i hde)]
      _ = ∑ d : ↥(G i.1).history.verticalDefects,
          ((TiltedIsing.isingEnergy n d.val.configuration : ℝ) -
            TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface) := by
          apply Finset.sum_congr rfl
          intro d hd
          exact_mod_cast hsingleEnergy ⟨i, d⟩
      _ = ∑ d ∈ (G i.1).history.verticalDefects,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface) := by
          have hunivDef : (Finset.univ : Finset (↥(G i.1).history.verticalDefects)) =
              (G i.1).history.verticalDefects.attach := by
            ext d
            simp
          rw [hunivDef]
          simpa only using Finset.sum_attach (G i.1).history.verticalDefects
            (fun d : AxisTorusDefect n Θ₁ Θ₂ 2 (G i.1).history.lower.finalSurface =>
              ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
                TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface))
      _ = (TiltedIsing.isingEnergy n (G i.1).history.interface : ℝ) -
          TiltedIsing.isingEnergy n (G i.1).history.lower.finalSurface :=
            (hgroupEnergy i).symm
  have htransport :
      (∑ d ∈ F,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n hLower.finalSurface)) =
      ∑ i ∈ I,
        ((TiltedIsing.isingEnergy n (G i).history.interface : ℝ) -
          TiltedIsing.isingEnergy n (G i).history.lower.finalSurface) := by
    rw [hFdecomp, Finset.sum_biUnion hgroupPairwise]
    have huniv : (Finset.univ : Finset (↥I)) = I.attach := by
      ext i
      simp
    rw [huniv]
    calc
      (∑ i ∈ I.attach, ∑ d ∈ groupFamily i,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n hLower.finalSurface)) =
        ∑ i ∈ I.attach,
          ((TiltedIsing.isingEnergy n (G i.val).history.interface : ℝ) -
            TiltedIsing.isingEnergy n (G i.val).history.lower.finalSurface) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hfamilyEnergy i
      _ = ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n (G i).history.interface : ℝ) -
            TiltedIsing.isingEnergy n (G i).history.lower.finalSurface) :=
              Finset.sum_attach I (fun i : ι =>
                ((TiltedIsing.isingEnergy n (G i).history.interface : ℝ) -
                  TiltedIsing.isingEnergy n (G i).history.lower.finalSurface))
  calc
    _ = (TiltedIsing.isingEnergy n
          (combineAxisDefectFamily n Θ₁ Θ₂ 2 hLower.finalSurface F hF) : ℝ) -
          TiltedIsing.isingEnergy n hLower.finalSurface := by rfl
    _ = ∑ d ∈ F,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n hLower.finalSurface) := by exact_mod_cast hjointReal
    _ = ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n (G i).history.interface : ℝ) -
            TiltedIsing.isingEnergy n (G i).history.lower.finalSurface) := htransport

/-- The lower-stage excess of the explicit flattened SOS history is the sum of the proposed
groups' lower-stage excesses (the proof of Lemma 3.24 [`lem:interface-components`]). -/
private theorem interfaceProposedLowerInsertedHistory_excess_sum
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    (interfaceProposedLowerInsertedHistory I G hgroups).excess =
      ∑ i ∈ I, (G i).history.lower.excess := by
  classical
  let J := interfaceProposedLowerIndexFinset I G
  let X := interfaceProposedLowerSosFamily I G
  have hspec := (interfaceProposedLowerInsertedHistory_spec I G hgroups).2.2.2.2
  have hsigma :
      (∑ a ∈ J,
        (sosIndependentHistoryComponentHistory
          (interfaceProposedLowerSosFamily I G a)).excess) =
        ∑ i ∈ I, ∑ C ∈ interfaceProposedLowerComponentFinset (G i),
          (sosIndependentHistoryComponentHistory
            (interfaceProposedLowerSosComponent (G i) C)).excess := by
    simpa [J, interfaceProposedLowerIndexFinset,
      interfaceProposedLowerSosFamily] using
      (Finset.sum_sigma I (fun i => interfaceProposedLowerComponentFinset (G i))
        (fun a => (sosIndependentHistoryComponentHistory
          (interfaceProposedLowerSosComponent (G a.1) a.2)).excess))
  calc
    (interfaceProposedLowerInsertedHistory I G hgroups).excess =
        ∑ a ∈ J,
          (sosIndependentHistoryComponentHistory
            (interfaceProposedLowerSosFamily I G a)).excess := by
      simpa [J, X] using hspec
    _ = ∑ i ∈ I, ∑ C ∈ interfaceProposedLowerComponentFinset (G i),
          (sosIndependentHistoryComponentHistory
            (interfaceProposedLowerSosComponent (G i) C)).excess := hsigma
    _ = ∑ i ∈ I, (G i).history.lower.excess := by
      apply Finset.sum_congr rfl
      intro i hi
      exact interfaceProposedLowerComponentHistories_excess_sum (G i)

/-- Independently supplied group histories can be inserted together. The lower history is the
explicit SOS insertion; the third-stage family is the union of the locally rebased group states;
the output interface is their simultaneous patch; and the exact complete-history excess is the
sum of the isolated group excesses (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedGroups_independentInsertion
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
      I G hgroups L hLocal
    ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      H.lower = L ∧
      H.lower.outerDefects = I.biUnion (fun i => (G i).history.lower.outerDefects) ∧
      H.lower.intermediate = L.intermediate ∧
      HEq H.lower.innerDefects L.innerDefects ∧
      H.lower.finalSurface = L.finalSurface ∧
      HEq H.verticalDefects V ∧
      H.interface = combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV ∧
      H.excess = ∑ i ∈ I, (G i).history.excess := by
  classical
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c = L.finalSurface c :=
    interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
    I G hgroups L hLocal
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  refine ⟨H, ?_⟩
  refine ⟨rfl, ?_, rfl, HEq.rfl, rfl, HEq.rfl, rfl, ?_⟩
  · exact interfaceProposedLowerInsertedHistory_outer_eq I G hgroups
  have hLower := interfaceProposedLowerInsertedHistory_excess_sum I G hgroups
  have hVertical := interfaceProposedInsertedVerticalEnergy I G hgroups L hLocal
  calc
    H.excess = H.lower.excess +
        ((TiltedIsing.isingEnergy n H.interface : ℝ) -
          TiltedIsing.isingEnergy n H.lower.finalSurface) :=
      CompleteInterfaceHistory.excess_eq_stages H
    _ = L.excess +
        ((TiltedIsing.isingEnergy n
            (combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV) : ℝ) -
          TiltedIsing.isingEnergy n L.finalSurface) := by rfl
    _ = ∑ i ∈ I, (G i).history.excess := by
      rw [hLower, hVertical, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact (CompleteInterfaceHistory.excess_eq_stages (G i).history).symm

end
end TiltedIsing.Impl.Interface

end

/-!
## Explicit proposed-group lower insertion

```lean
theorem interfaceProposedLowerInsertedHistory_spec {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))):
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
    let h := interfaceProposedLowerInsertedHistory I G hgroups
    h.outerDefects = sosIndependentOuterFamily J X ∧
      h.intermediate = H ∧ HEq h.innerDefects K ∧
      h.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1 H K hK ∧
      twoStepHistory.excess h = ∑ a ∈ J,
        (sosIndependentHistoryComponentHistory (X a)).excess
```

* `I` indexes the separately proposed group histories; `G i` is a complete isolated group and
  `hgroups` is pairwise disjointness of the source assigned footprints.
* `J` flattens the actual lower SOS components of those histories; `X` maps each index to its
  `SosIndependentHistoryComponent`.
* The four state clauses identify the combined outer union, first intermediate, rebased inner
  union, and final lower patch. The last clause is the exact sum of the lower component excesses.
* The specification follows `sosIndependentInsertedHistory_spec`, not the existential-only
  statement `sosCarriedInsertion`.
* The full third-stage interface insertion remains the enclosing node; this helper only records
  its concrete lower part.
-/

/-!
## Helper statements for proposed-group insertion

### `interfaceProposedLowerInsertedHistory_intermediate_local`

Source text: the proof of Lemma 3.24 [`lem:interface-components`]. `I` indexes the separate histories, `G i`
is the full history for one group, `hgroups` is the pairwise disjointness of their assigned
footprints, `d` is a vertical state of group `i`, and `hz` selects its two-square neighborhood.
The conclusion states that the explicit joint lower history has the same intermediate spins as
group `i` on every height of that column. Its proof excludes each other group's outer states by
the shared `columnReferenceFace` witness, then uses `combineAxisDefectSubfamily_eq_of_changesRetained`.

### `interfaceProposedGroups_verticalSupports_separated`

Source text: the proof of Lemma 3.24 [`lem:interface-components`]. The source supports `hq`, `hr`, the group
indices `i`, `j`, and their disjoint group footprints are the complete inputs. The conclusion
forbids equality or quotient star adjacency of supports from distinct groups. A contact gives
one lifted square in both radius-two neighborhoods and hence the same `columnReferenceFace` in
both assigned group footprints.

### `interfaceProposedCompleteHistory_of_localAgreement`

This is deliberately conditional. It takes the source's required lower-reference agreement on
each third-stage support neighborhood and constructs the actual `CompleteInterfaceHistory` over
the explicitly inserted lower history. It is not the source node: the unconditional derivation of
that local-agreement field and the total excess identity remain obligations of
`lem:interface-components#independent-insertion`.
-/

/-!
## `lem:interface-components#independent-insertion`

```lean
theorem interfaceProposedGroups_independentInsertion
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
      I G hgroups L hLocal
    ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      H.lower = L ∧
      H.lower.outerDefects = I.biUnion (fun i => (G i).history.lower.outerDefects) ∧
      H.lower.intermediate = L.intermediate ∧
      HEq H.lower.innerDefects L.innerDefects ∧
      H.lower.finalSurface = L.finalSurface ∧
      HEq H.verticalDefects V ∧
      H.interface = combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV ∧
      H.excess = ∑ i ∈ I, (G i).history.excess
```

* The finite family of proposed group histories is quantified by `I` and `G`; each group history
  uses the same reference encoded in `InterfaceProposedGroupHistory` (source the proof of Lemma 3.24 [`lem:interface-components`]).
* Pairwise disjointness of the assigned group footprints is the premise `hgroups` (source the proof of Lemma 3.24 [`lem:interface-components`]).
* The unchanged local reference data is the definition `hLocal`, derived from
  `interfaceProposedInsertedLower_localAgreement` on every third-stage defect's two-square
  neighborhood (source the proof of Lemma 3.24 [`lem:interface-components`]).
* The joint SOS lower history is `L`, identified by `H.lower = L`; its outer union, intermediate,
  inner family, and final surface are identified by the next four clauses (source the proof of Lemma 3.24 [`lem:interface-components`]).
* The third-stage family rebased over the joint lower reference is `V`, identified by
  `HEq H.verticalDefects V`; `hV` certifies separation (source the proof of Lemma 3.24 [`lem:interface-components`]).
* The simultaneous interface patch is the displayed equality for `H.interface` (source
  the proof of Lemma 3.24 [`lem:interface-components`]).
* Exact additivity of the complete excess is the final equality (source the proof of Lemma 3.24 [`lem:interface-components`]; it combines
  lower-stage excess additivity and third-stage energy additivity).

-/
