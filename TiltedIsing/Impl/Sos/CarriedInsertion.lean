-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedComponents
public import TiltedIsing.Impl.Interface.RemovedFaces
public import TiltedIsing.Impl.Interface.IsolatedInnerReference
public import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Inserting independent carried components

The outer union is formed first. The first lemma below proves that this union leaves every
retained inner two-square neighborhood unchanged, using the common oriented face carriers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The intermediate made from all outer defects of a finite independent component family. -/
noncomputable def sosIndependentIntermediate {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) : Cube → Bool :=
  combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
    (sosIndependentOuterFamily I X)
    (sosIndependentOuterFamily_separated I X hdisj)

/-- Adding outer defects of disjoint carried components leaves every retained inner
neighborhood unchanged. The reference face at the top of the inner column is either common
with phi, in which case disjoint footprints forbid its removal, or created by its own outer
component, in which case separated supports preserve it (source §3.2.1 [`sec:sos-histories`]). -/
theorem sosIndependentIntermediate_eq_on_innerNeighborhood
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (i : ι) (hi : i ∈ I)
    (g : HistoryInnerDefect (X i).history)
    (hgComponent :
      (historyOverlapGraph (X i).history).connectedComponentMk (Sum.inr g) =
        (X i).component) :
    ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
      sosIndependentIntermediate I X hdisj c =
        sosSelectedIntermediate (X i).history
          (fun C => C = (X i).component) c := by
  classical
  let h₀ := (X i).history
  let keep : (historyOverlapGraph h₀).ConnectedComponent → Prop :=
    fun C => C = (X i).component
  let Hᵢ := sosSelectedIntermediate h₀ keep
  let F := sosIndependentOuterFamily I X
  let hF := sosIndependentOuterFamily_separated I X hdisj
  let H := combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F hF
  have hout := sosIndependentOuterFamily_intermediate I X hdisj
  obtain ⟨hHperiodic, hHmsos, _, _⟩ := hout
  have hHᵢmsos : IsHMSOSSurface Hᵢ := sosSelectedIntermediate_hmsos h₀ keep
  have hHᵢperiodic : ∃ M : ℕ, Hᵢ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    sosSelectedIntermediate_periodic h₀ keep
  have hlocal (z : Cube)
      (hz : axisPlanePoint 1 z ∈ nbhd2 (axisSupportLift 1 g.val.support)) :
      Hᵢ z = h₀.intermediate z :=
    sosSelectedIntermediate_eq_on_retainedInnerNeighborhood h₀ keep g
      (by simpa [keep] using hgComponent) z hz
  have hendsH := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHperiodic.choose H
    hHperiodic.choose_spec 1
  have hendsHᵢ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHᵢperiodic.choose Hᵢ
    hHᵢperiodic.choose_spec 1
  have hgraphH := axisHeightGraph_of_antitone 1 H
    (carriedHmsos_antitoneIn1 H hHmsos) hendsH
  have hgraphHᵢ := axisHeightGraph_of_antitone 1 Hᵢ
    (carriedHmsos_antitoneIn1 Hᵢ hHᵢmsos) hendsHᵢ
  let topH : Square → ℤ := fun x => charge (axisDefectSupport.axisFiber 1 H x)
  let topHᵢ : Square → ℤ := fun x => charge (axisDefectSupport.axisFiber 1 Hᵢ x)
  intro c hc
  change H c = Hᵢ c
  by_contra hchange
  let x := axisPlanePoint 1 c
  have hcAxis : axisColumnCube 1 x (cubeCoord c 1) = c := by
    rfl
  have htopNe : topH x ≠ topHᵢ x := by
    intro heq
    apply hchange
    have htop :
        charge (axisDefectSupport.axisFiber 1 H x) =
          charge (axisDefectSupport.axisFiber 1 Hᵢ x) := by
      simpa [topH, topHᵢ] using heq
    have hgraphEq :
        H (axisColumnCube 1 x (cubeCoord c 1)) =
          Hᵢ (axisColumnCube 1 x (cubeCoord c 1)) := by
      calc
        H (axisColumnCube 1 x (cubeCoord c 1)) =
            decide (cubeCoord c 1 < topH x) := by
          simpa [topH] using hgraphH x (cubeCoord c 1)
        _ = decide (cubeCoord c 1 < topHᵢ x) := by rw [heq]
        _ = Hᵢ (axisColumnCube 1 x (cubeCoord c 1)) := by
          symm
          simpa [topHᵢ] using hgraphHᵢ x (cubeCoord c 1)
    simpa [hcAxis] using hgraphEq
  let q := axisColumnDot 1 x (topHᵢ x)
  have hqHᵢ : q ∈ orientedReferenceFaces Hᵢ := by
    change axisColumnDot 1 x (topHᵢ x) ∈ orientedReferenceFaces Hᵢ
    exact (axisColumnDot_mem_iff 1 Hᵢ topHᵢ hgraphHᵢ x (topHᵢ x)).mpr rfl
  have hqNotH : q ∉ orientedReferenceFaces H := by
    intro hq
    have heq := (axisColumnDot_mem_iff 1 H topH hgraphH x (topHᵢ x)).mp hq
    exact htopNe heq.symm
  have hqPlane0 : axisPlanePoint 1 q.1.1 = x := by
    simp [q, axisColumnDot, axisColumnCube_plane]
  have hqPlane1 :
      axisPlanePoint 1 (q.1.1 + TiltedIsing.unitVec q.1.2) = x := by
    dsimp [q, axisColumnDot]
    rw [← axisColumnCube_succ]
    rw [show topHᵢ x - 1 + 1 = topHᵢ x by omega]
    simp
  have hqH₀ : q ∈ orientedReferenceFaces h₀.intermediate := by
    apply (orientedReferenceFaces_mem_congr Hᵢ h₀.intermediate q ?_ ?_).mp hqHᵢ
    · exact hlocal q.1.1 (hqPlane0 ▸ hc)
    · exact hlocal (q.1.1 + TiltedIsing.unitVec q.1.2) (hqPlane1 ▸ hc)
  have hqQ : q ∈ historyInnerFootprint h₀ g := by
    change q ∈ axisReferenceFootprint 1 h₀.intermediate
      (nbhd2 (axisSupportLift 1 g.val.support))
    refine ⟨hqH₀, ?_, ?_⟩
    · exact hqPlane0 ▸ hc
    · exact hqPlane1 ▸ hc
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · have hqComponent : q ∈ sosIndependentHistoryComponentFootprint (X i) := by
      have hcarrier : q ∈ historyFaceCarrier h₀ q := by
        rw [historyFaceCarrier_eq_singleton h₀ q ⟨hqH₀, hqφ⟩]
        simp
      have hassigned : q ∈ historyAssignedFootprint h₀ (Sum.inr g) := by
        change q ∈ historyCarriedFootprint h₀ g
        exact Set.mem_iUnion₂.mpr ⟨q, hqQ, hcarrier⟩
      change q ∈ historyFootprint h₀ (X i).component
      rw [← hgComponent]
      exact historyAssignedFootprint_subset_component h₀ (Sum.inr g) hassigned
    obtain ⟨e, he, hremove⟩ := combineAxisDefectFamily_removed_face F hF q
      ⟨hqφ, hqNotH⟩
    rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
    have hqComponentJ :
        q ∈ sosIndependentHistoryComponentFootprint (X j) := by
      apply sosIndependentHistoryComponent_outerFootprint_subset (X j)
        ⟨e, hej⟩
      exact axisDefectRemovedFaces_subset e hremove
    by_cases hji : j = i
    · subst j
      have htouch := axisDefect_changedFace_incident e q (Or.inr hremove)
      have hnotMember : q ∉ orientedReferenceFaces e.configuration := hremove.2
      exact hnotMember ((combineAxisDefectFamily_face_congr
        (sosSelectedOuterSubfamily h₀ keep)
        (sosSelectedOuterSubfamily_separated h₀ keep)
        e hej q htouch).mp hqHᵢ)
    · exact (Set.disjoint_left.mp (hdisj i hi j hj (Ne.symm hji)))
        hqComponent hqComponentJ
  · have hqAddedOriginal : q ∈ orientedReferenceFaces h₀.intermediate \
        orientedReferenceFaces φ.1 := ⟨hqH₀, hqφ⟩
    obtain ⟨a, hcreator, _huniq⟩ := history_unique_creator h₀ q hqAddedOriginal
    have hcarrier_eq := historyFaceCarrier_eq_outerFootprint h₀ q hqAddedOriginal a hcreator
    obtain ⟨r, hr⟩ := historyOuterFootprint_nonempty h₀ a
    have hrCarried : r ∈ historyCarriedFootprint h₀ g := by
      exact Set.mem_iUnion₂.mpr ⟨q, hqQ, by rw [hcarrier_eq]; exact hr⟩
    have hsame := history_same_component_of_common_face h₀
      (Sum.inl a) (Sum.inr g) r
      (by simpa [historyAssignedFootprint] using hr)
      (by simpa [historyAssignedFootprint] using hrCarried)
    have haKeep : keep
        ((historyOverlapGraph h₀).connectedComponentMk (Sum.inl a)) := by
      simpa [keep] using hsame.trans hgComponent
    have haSelected : a.val ∈
        (sosIndependentHistoryComponentHistory (X i)).outerDefects := by
      have haFiltered : a.val ∈ sosSelectedOuterSubfamily h₀ keep :=
        Finset.mem_filter.mpr ⟨a.property, ⟨a.property, haKeep⟩⟩
      simpa [sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using haFiltered
    have haFamily : a.val ∈ F :=
      Finset.mem_biUnion.mpr ⟨i, hi, haSelected⟩
    have htouch := axisDefect_changedFace_incident a.val q (Or.inl hcreator)
    have hqConfig : q ∈ orientedReferenceFaces a.val.configuration := hcreator.1
    have hqGlobal := (combineAxisDefectFamily_face_congr F hF a.val haFamily q htouch).mpr
      hqConfig
    exact hqNotH hqGlobal

/-- The global intermediate agrees near every inner defect of the one-component history. -/
theorem sosIndependentIntermediate_eq_on_componentInnerNeighborhood
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (i : ι) (hi : i ∈ I)
    (g : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i))) :
    ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
      sosIndependentIntermediate I X hdisj c =
        (sosIndependentHistoryComponentHistory (X i)).intermediate c := by
  classical
  let h₀ := (X i).history
  let keep : (historyOverlapGraph h₀).ConnectedComponent → Prop :=
    fun C => C = (X i).component
  have hmem : g.val ∈ sosSelectedRebasedInnerFamily h₀ keep := by
    change g.val ∈ (sosIndependentHistoryComponentHistory (X i)).innerDefects
    simpa [sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using g.property
  obtain ⟨g₀, _, hgEq⟩ := Finset.mem_image.mp hmem
  have hsupportEq : g₀.1.val.support = g.val.support := by
    have h := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h₀ keep) => d.support)
      hgEq
    simpa [sosSelectedInnerRebaseIndex_support] using h
  have hcomponent :
      (historyOverlapGraph h₀).connectedComponentMk (Sum.inr g₀.1) = (X i).component := by
    simpa [keep] using g₀.2
  have hlocalGlobal := sosIndependentIntermediate_eq_on_innerNeighborhood
    I X hdisj i hi g₀.1 hcomponent
  intro c hc
  have hc₀ : axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g₀.1.val.support) := by
    simpa [hsupportEq] using hc
  calc
    sosIndependentIntermediate I X hdisj c = sosSelectedIntermediate h₀ keep c :=
      hlocalGlobal c hc₀
    _ = (sosIndependentHistoryComponentHistory (X i)).intermediate c := by
      rfl

/-- The carried footprint of an inner state in a one-component history lies in the original
history component footprint. -/
theorem sosIndependentComponent_carriedInnerFootprint_subset
    {ι : Type*}
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (i : ι)
    (g : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i))) :
    historyCarriedFootprint (sosIndependentHistoryComponentHistory (X i)) g ⊆
      sosIndependentHistoryComponentFootprint (X i) := by
  classical
  let h₀ := (X i).history
  let hᵢ := sosIndependentHistoryComponentHistory (X i)
  let keep : (historyOverlapGraph h₀).ConnectedComponent → Prop :=
    fun C => C = (X i).component
  have hmem : g.val ∈ sosSelectedRebasedInnerFamily h₀ keep := by
    change g.val ∈ hᵢ.innerDefects
    simpa [hᵢ, sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using
      g.property
  obtain ⟨g₀, _, hgEq⟩ := Finset.mem_image.mp hmem
  have hcomponent :
      (historyOverlapGraph h₀).connectedComponentMk (Sum.inr g₀.1) = (X i).component := by
    simpa [keep] using g₀.2
  have hsupportEq : g₀.1.val.support = g.val.support := by
    have h := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h₀ keep) => d.support)
      hgEq
    simpa [sosSelectedInnerRebaseIndex_support] using h
  have hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g₀.1.val.support) →
      hᵢ.intermediate c = h₀.intermediate c := by
    intro c hc
    have h := sosSelectedIntermediate_eq_on_retainedInnerNeighborhood
      h₀ keep g₀.1 (by simpa [keep] using g₀.2) c hc
    simpa [hᵢ, sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using h
  intro r hr
  rcases Set.mem_iUnion₂.mp hr with ⟨q, hq, hcarrier⟩
  have hqOld : q ∈ historyInnerFootprint h₀ g₀.1 := by
    rcases hq with ⟨hqH, hq0, hq1⟩
    have hq0old : axisPlanePoint 1 q.1.1 ∈
        nbhd2 (axisSupportLift 1 g₀.1.val.support) := by
      simpa [hsupportEq] using hq0
    have hq1old : axisPlanePoint 1 (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        nbhd2 (axisSupportLift 1 g₀.1.val.support) := by
      simpa [hsupportEq] using hq1
    have heq0 := hlocal q.1.1 hq0old
    have heq1 := hlocal (q.1.1 + TiltedIsing.unitVec q.1.2) hq1old
    refine ⟨(orientedReferenceFaces_mem_congr hᵢ.intermediate h₀.intermediate q heq0 heq1).mp hqH,
      hq0old, hq1old⟩
  have hcarrierOld : r ∈ historyFaceCarrier h₀ q := by
    by_cases hqφ : q ∈ orientedReferenceFaces φ.1
    · have hqI : q ∈ orientedReferenceFaces hᵢ.intermediate ∩ orientedReferenceFaces φ.1 :=
        ⟨hq.1, hqφ⟩
      have hq0I : q ∈ orientedReferenceFaces h₀.intermediate ∩ orientedReferenceFaces φ.1 :=
        ⟨hqOld.1, hqφ⟩
      change r ∈ historyFaceCarrier hᵢ q at hcarrier
      rw [historyFaceCarrier_eq_singleton hᵢ q hqI] at hcarrier
      rw [historyFaceCarrier_eq_singleton h₀ q hq0I]
      exact hcarrier
    · have hqNewI : q ∈ orientedReferenceFaces hᵢ.intermediate \
        orientedReferenceFaces φ.1 := ⟨hq.1, hqφ⟩
      have hqNew0 : q ∈ orientedReferenceFaces h₀.intermediate \
        orientedReferenceFaces φ.1 := ⟨hqOld.1, hqφ⟩
      obtain ⟨aᵢ, haddedᵢ, _huniqᵢ⟩ := history_unique_creator hᵢ q hqNewI
      have haSelected : aᵢ.val ∈ sosSelectedOuterSubfamily h₀ keep := by
        simpa [hᵢ, sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using
          aᵢ.property
      let a₀ : HistoryOuterDefect h₀ := ⟨aᵢ.val, (Finset.mem_filter.mp haSelected).1⟩
      have hcreator₀ : q ∈ axisDefectAddedFaces a₀.val := haddedᵢ
      change r ∈ historyFaceCarrier hᵢ q at hcarrier
      rw [historyFaceCarrier_eq_outerFootprint hᵢ q hqNewI aᵢ haddedᵢ] at hcarrier
      rw [historyFaceCarrier_eq_outerFootprint h₀ q hqNew0 a₀ hcreator₀]
      simpa [historyOuterFootprint, a₀] using hcarrier
  have hassigned : r ∈ historyAssignedFootprint h₀ (Sum.inr g₀.1) := by
    change r ∈ historyCarriedFootprint h₀ g₀.1
    exact Set.mem_iUnion₂.mpr ⟨q, hqOld, hcarrierOld⟩
  change r ∈ historyFootprint h₀ (X i).component
  rw [← hcomponent]
  exact historyAssignedFootprint_subset_component h₀ (Sum.inr g₀.1) hassigned

/-- Adjacent inner supports have a common dot-and-wall face on their shared HMSOS reference. -/
theorem sosInnerReferenceFootprints_inter_of_supportTouch
    (H : Cube → Bool)
    (hHperiodic : ∃ M : ℕ, H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface H)
    (D E : Set (AxisSquareTorus n Θ₁ Θ₂ 1))
    {q r : AxisSquareTorus n Θ₁ Θ₂ 1}
    (hq : q ∈ D) (hr : r ∈ E)
    (htouch : q = r ∨ AxisQuotientSqStarAdj 1 q r) :
    (axisReferenceFootprint 1 H (nbhd2 (axisSupportLift 1 D)) ∩
      axisReferenceFootprint 1 H (nbhd2 (axisSupportLift 1 E))).Nonempty := by
  obtain ⟨x, hxD, hxE⟩ :
      ∃ x : Square, x ∈ nbhd2 (axisSupportLift 1 D) ∧
        x ∈ nbhd2 (axisSupportLift 1 E) := by
    rcases htouch with hqr | hadj
    · obtain ⟨x, hxq⟩ := QuotientAddGroup.mk_surjective q
      have hxqD : x ∈ axisSupportLift 1 D := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ D
        rw [hxq]
        exact hq
      have hxqE : x ∈ axisSupportLift 1 E := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ E
        rw [hxq, hqr]
        exact hr
      exact ⟨x,
        Interface.mem_nbhd2_of_sqStarDist_le hxqD (by simp [sqStarDist_eq_supDist]),
        Interface.mem_nbhd2_of_sqStarDist_le hxqE (by simp [sqStarDist_eq_supDist])⟩
    · obtain ⟨x, y, hxq, hyr, hxy⟩ := hadj
      have hxqD : x ∈ axisSupportLift 1 D := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ D
        rw [hxq]
        exact hq
      have hyqE : y ∈ axisSupportLift 1 E := by
        change (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ E
        rw [hyr]
        exact hr
      have hdist : sqStarDist x y ≤ 2 := by
        rw [sqStarDist_eq_supDist, hxy.2]
        decide
      exact ⟨x,
        Interface.mem_nbhd2_of_sqStarDist_le hxqD (by simp [sqStarDist_eq_supDist]),
        Interface.mem_nbhd2_of_sqStarDist_le hyqE hdist⟩
  obtain ⟨c, hc, htop, hbottom⟩ := axisReferenceDot_exists 1 H
    (carriedHmsos_antitoneIn1 H hHmsos)
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHperiodic.choose H
      hHperiodic.choose_spec 1) x
  let face : OrientedReferenceFace := ((c, 1), true)
  have hstep : axisPlanePoint 1 (c + TiltedIsing.unitVec 1) = axisPlanePoint 1 c := by
    simp [axisPlanePoint, TiltedIsing.unitVec]
  have hface (N : Set Square) (hN : x ∈ N) :
      face ∈ axisReferenceFootprint 1 H N := by
    refine ⟨?_, ?_, ?_⟩
    · change H c ≠ H (c + TiltedIsing.unitVec 1) ∧ H c = true
      exact ⟨by simp [htop, hbottom], htop⟩
    · simpa [face, hc] using hN
    · simpa [face, hstep, hc] using hN
  exact ⟨face, hface _ hxD, hface _ hxE⟩

/-- If two independent components have inner supports that touch on the combined intermediate,
their original reference footprints intersect, contradicting independence. -/
theorem sosIndependentInnerSupportTouch_false
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj))
    (i j : ι) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (g : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i)))
    (k : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X j)))
    {q r : AxisSquareTorus n Θ₁ Θ₂ 1}
    (hq : q ∈ g.val.support) (hr : r ∈ k.val.support)
    (htouch : q = r ∨ AxisQuotientSqStarAdj 1 q r) : False := by
  let H := sosIndependentIntermediate I X hdisj
  let hᵢ := sosIndependentHistoryComponentHistory (X i)
  let hⱼ := sosIndependentHistoryComponentHistory (X j)
  obtain ⟨face, hfacePair⟩ := sosInnerReferenceFootprints_inter_of_supportTouch
    H hHperiodic hHmsos g.val.support k.val.support hq hr htouch
  have hfaceI : face ∈ axisReferenceFootprint 1 H
      (nbhd2 (axisSupportLift 1 g.val.support)) := hfacePair.1
  have hfaceJ : face ∈ axisReferenceFootprint 1 H
      (nbhd2 (axisSupportLift 1 k.val.support)) := hfacePair.2
  rcases hfaceI with ⟨hfaceH, hstartI, hendI⟩
  rcases hfaceJ with ⟨_, hstartJ, hendJ⟩
  have hlocalI := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
    I X hdisj i hi g
  have hlocalJ := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
    I X hdisj j hj k
  have hfaceHi : face ∈ orientedReferenceFaces hᵢ.intermediate :=
    (orientedReferenceFaces_mem_congr H hᵢ.intermediate face
      (hlocalI face.1.1 hstartI)
      (hlocalI (face.1.1 + TiltedIsing.unitVec face.1.2) hendI)).mp hfaceH
  have hfaceHj : face ∈ orientedReferenceFaces hⱼ.intermediate :=
    (orientedReferenceFaces_mem_congr H hⱼ.intermediate face
      (hlocalJ face.1.1 hstartJ)
      (hlocalJ (face.1.1 + TiltedIsing.unitVec face.1.2) hendJ)).mp hfaceH
  have hinnerI : face ∈ historyInnerFootprint hᵢ g := by
    exact ⟨hfaceHi, hstartI, hendI⟩
  have hinnerJ : face ∈ historyInnerFootprint hⱼ k := by
    exact ⟨hfaceHj, hstartJ, hendJ⟩
  by_cases hfaceφ : face ∈ orientedReferenceFaces φ.1
  · have hcarrierI : face ∈ historyFaceCarrier hᵢ face := by
      rw [historyFaceCarrier_eq_singleton hᵢ face ⟨hfaceHi, hfaceφ⟩]
      simp
    have hcarrierJ : face ∈ historyFaceCarrier hⱼ face := by
      rw [historyFaceCarrier_eq_singleton hⱼ face ⟨hfaceHj, hfaceφ⟩]
      simp
    have hcarriedI : face ∈ historyCarriedFootprint hᵢ g :=
      Set.mem_iUnion₂.mpr ⟨face, hinnerI, hcarrierI⟩
    have hcarriedJ : face ∈ historyCarriedFootprint hⱼ k :=
      Set.mem_iUnion₂.mpr ⟨face, hinnerJ, hcarrierJ⟩
    exact (Set.disjoint_left.mp (hdisj i hi j hj hij))
      ((sosIndependentComponent_carriedInnerFootprint_subset X i g) hcarriedI)
      ((sosIndependentComponent_carriedInnerFootprint_subset X j k) hcarriedJ)
  · have hnewH : face ∈ orientedReferenceFaces H \
        orientedReferenceFaces φ.1 := ⟨hfaceH, hfaceφ⟩
    let F := sosIndependentOuterFamily I X
    let hF := sosIndependentOuterFamily_separated I X hdisj
    have hnewPatch : face ∈ orientedReferenceFaces
        (combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F hF) \
          orientedReferenceFaces φ.1 := by
      simpa [H, F, hF, sosIndependentIntermediate] using hnewH
    obtain ⟨e, hePair, heUnique⟩ :=
      combineAxisDefectFamily_unique_creator F hF face hnewPatch
    have hnewI : face ∈ orientedReferenceFaces hᵢ.intermediate \
        orientedReferenceFaces φ.1 := ⟨hfaceHi, hfaceφ⟩
    have hnewJ : face ∈ orientedReferenceFaces hⱼ.intermediate \
        orientedReferenceFaces φ.1 := ⟨hfaceHj, hfaceφ⟩
    obtain ⟨aᵢ, haddedI, _huniqI⟩ := history_unique_creator hᵢ face hnewI
    obtain ⟨aⱼ, haddedJ, _huniqJ⟩ := history_unique_creator hⱼ face hnewJ
    have haSelectedI : aᵢ.val ∈ sosSelectedOuterSubfamily (X i).history
        (fun C => C = (X i).component) := by
      simpa [hᵢ, sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using
        aᵢ.property
    have haSelectedJ : aⱼ.val ∈ sosSelectedOuterSubfamily (X j).history
        (fun C => C = (X j).component) := by
      simpa [hⱼ, sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using
        aⱼ.property
    have haFamilyI : aᵢ.val ∈ F := Finset.mem_biUnion.mpr ⟨i, hi, haSelectedI⟩
    have haFamilyJ : aⱼ.val ∈ F := Finset.mem_biUnion.mpr ⟨j, hj, haSelectedJ⟩
    have heI := heUnique aᵢ.val ⟨haFamilyI, haddedI⟩
    have heJ := heUnique aⱼ.val ⟨haFamilyJ, haddedJ⟩
    have hsameCreator : aᵢ.val = aⱼ.val := heI.trans heJ.symm
    obtain ⟨s, hs⟩ := historyOuterFootprint_nonempty hᵢ aᵢ
    have hsJ : s ∈ historyOuterFootprint hⱼ aⱼ := by
      simpa [historyOuterFootprint, hsameCreator, hᵢ, hⱼ] using hs
    exact (Set.disjoint_left.mp (hdisj i hi j hj hij))
      (sosIndependentHistoryComponent_outerFootprint_subset (X i) aᵢ hs)
      (sosIndependentHistoryComponent_outerFootprint_subset (X j) aⱼ hsJ)

/-- Rebase one admissible inner state across a locally unchanged reference. -/
theorem sosRebasedInner_antitoneIn2
    {H₀ H : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 H₀)
    (hD : IsSosInputSurface d.configuration) (hH : IsHMSOSSurface H)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) → H c = H₀ c) :
    AntitoneIn 2
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₀))
        (by
          intro a ha b hb hab q hq r hr
          have ha' : a = d := Finset.mem_singleton.mp ha
          have hb' : b = d := Finset.mem_singleton.mp hb
          subst a
          subst b
          exact (hab rfl).elim) H) := by
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₀) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  let cfg := rebaseAxisDefectPatch F hsep H
  have hnewmono : AntitoneIn 2 H := carriedHmsos_antitoneIn2 H hH
  intro c
  let q : AxisSquareTorus n Θ₁ Θ₂ 1 := QuotientAddGroup.mk (axisPlanePoint 1 c)
  let r : AxisSquareTorus n Θ₁ Θ₂ 1 :=
    QuotientAddGroup.mk (axisPlanePoint 1 (stepCube c 2))
  have hadj := carriedAxisOnePlane_step_adj c
  change cfg (stepCube c 2) ≤ cfg c
  by_cases hq : q ∈ d.support
  · have hp : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
      simpa [q, axisSupportLift] using hq
    have hcfgc := carried_rebase_singleton_eq_on_support (H' := H) d hsep c hp
    by_cases hr : r ∈ d.support
    · have hp' : axisPlanePoint 1 (stepCube c 2) ∈ axisSupportLift 1 d.support := by
        simpa [r, axisSupportLift] using hr
      have hcfgstep := carried_rebase_singleton_eq_on_support (H' := H) d hsep
        (stepCube c 2) hp'
      calc
        cfg (stepCube c 2) = d.configuration (stepCube c 2) := hcfgstep
        _ ≤ d.configuration c := hD c
        _ = cfg c := hcfgc.symm
    · have hp' : axisPlanePoint 1 (stepCube c 2) ∉ axisSupportLift 1 d.support := by
        simpa [r, axisSupportLift] using hr
      have hcfgstep := carried_rebase_singleton_eq_of_outside_support (H' := H)
        d hsep (stepCube c 2) hr
      have hnewstep : H (stepCube c 2) = H₀ (stepCube c 2) := by
        apply hlocal
        exact carried_mem_nbhd2_of_adjacent hp hadj
      have hdstep : d.configuration (stepCube c 2) = H₀ (stepCube c 2) := by
        have hf := carried_fiber_eq_of_outside_support d hr
        have hv := congrFun hf (cubeCoord (stepCube c 2) 1)
        simpa [fiber, setCubeCoord, cubeCoord] using hv
      calc
        cfg (stepCube c 2) = H (stepCube c 2) := hcfgstep
        _ = H₀ (stepCube c 2) := hnewstep
        _ = d.configuration (stepCube c 2) := hdstep.symm
        _ ≤ d.configuration c := hD c
        _ = cfg c := hcfgc.symm
  · have hcfgc := carried_rebase_singleton_eq_of_outside_support (H' := H) d hsep c hq
    by_cases hr : r ∈ d.support
    · have hp' : axisPlanePoint 1 (stepCube c 2) ∈ axisSupportLift 1 d.support := by
        simpa [r, axisSupportLift] using hr
      have hcfgstep := carried_rebase_singleton_eq_on_support (H' := H) d hsep
        (stepCube c 2) hp'
      have hnewc : H c = H₀ c := by
        apply hlocal
        exact carried_mem_nbhd2_of_adjacent hp' (sqStarGraph.adj_symm hadj)
      have hdc : d.configuration c = H₀ c := by
        have hf := carried_fiber_eq_of_outside_support d hq
        have hv := congrFun hf (cubeCoord c 1)
        simpa [fiber, setCubeCoord, cubeCoord] using hv
      calc
        cfg (stepCube c 2) = d.configuration (stepCube c 2) := hcfgstep
        _ ≤ d.configuration c := hD c
        _ = H₀ c := hdc
        _ = H c := hnewc.symm
        _ = cfg c := hcfgc.symm
    · have hcfgstep := carried_rebase_singleton_eq_of_outside_support (H' := H)
        d hsep (stepCube c 2) hr
      calc
        cfg (stepCube c 2) = H (stepCube c 2) := hcfgstep
        _ ≤ H c := hnewmono c
        _ = cfg c := hcfgc.symm

/-- An isolated SOS defect transported to a new HMSOS reference that agrees with its old
reference on the defect's two-square neighborhood. Its support is unchanged and its no-bubble
certificate is proved from the transported monotonicity (§3.2.1 [`sec:sos-histories`]). -/
noncomputable def sosRebasedInnerDefect
    {H₀ H : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 H₀)
    (hD : IsSosInputSurface d.configuration)
    (hHperiodic : ∃ M : ℕ, H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hH : IsHMSOSSurface H)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) → H c = H₀ c) :
    AxisTorusDefect n Θ₁ Θ₂ 1 H := by
  classical
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₀) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  let cfg := rebaseAxisDefectPatch F hsep H
  have hperiodic : ∃ M : ℕ, cfg ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    have hp := rebaseAxisDefectPatch_periodic F hsep
      (⟨H, hHperiodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
    simpa [cfg] using hp
  have hanti := sosRebasedInner_antitoneIn2 d hD hH hlocal
  refine ⟨cfg, d.support, ?_, ?_, ?_, d.connected⟩
  · exact ⟨hperiodic.choose, hperiodic.choose_spec,
      sosAntitoneIn2_isBubbleFree hperiodic.choose cfg hanti⟩
  · have hcfgEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hperiodic.choose cfg
      hperiodic.choose_spec 1
    have hdEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂
      d.periodicBubbleFree.choose d.configuration d.periodicBubbleFree.choose_spec.1 1
    have hHEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHperiodic.choose H
      hHperiodic.choose_spec 1
    funext c
    let q : AxisSquareTorus n Θ₁ Θ₂ 1 := QuotientAddGroup.mk (axisPlanePoint 1 c)
    by_cases hq : q ∈ d.support
    · have hp : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
        simpa [q, axisSupportLift] using hq
      have hfiber : fiber 1 cfg c = fiber 1 d.configuration c := by
        funext z
        have hpz : axisPlanePoint 1 (setCubeCoord c 1 z) ∈
            axisSupportLift 1 d.support := by
          simpa [axisPlanePoint, setCubeCoord, cubeCoord, axisSupportLift] using hp
        exact carried_rebase_singleton_eq_on_support (H' := H) d hsep
          (setCubeCoord c 1 z) hpz
      have hlocalc := hlocal c (carried_selected_support_mem_nbhd2 d
        (axisPlanePoint 1 c) hp)
      calc
        tetris 1 cfg c = tetris 1 d.configuration c := by
          rw [tetris_apply 1 cfg hcfgEnds c, tetris_apply 1 d.configuration hdEnds c,
            hfiber]
        _ = H₀ c := congrFun d.tetrisImage c
        _ = H c := hlocalc.symm
    · have hfiber : fiber 1 cfg c = fiber 1 H c := by
        funext z
        have hqz : (QuotientAddGroup.mk
            (axisPlanePoint 1 (setCubeCoord c 1 z)) : AxisSquareTorus n Θ₁ Θ₂ 1) ∉
            d.support := by
          simpa [q, axisPlanePoint, setCubeCoord, cubeCoord] using hq
        exact carried_rebase_singleton_eq_of_outside_support (H' := H) d hsep
          (setCubeCoord c 1 z) hqz
      have hfix : tetris 1 H = H := tetris_eq_self_of_antitone 1 H
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHperiodic.choose H
          hHperiodic.choose_spec 1) (carriedHmsos_antitoneIn1 H hH)
      calc
        tetris 1 cfg c = tetris 1 H c := by
          rw [tetris_apply 1 cfg hcfgEnds c, tetris_apply 1 H hHEnds c, hfiber]
        _ = H c := congrFun hfix c
  · ext v
    change (fiber 1 cfg (v.1, 0, v.2) ≠ fiber 1 H (v.1, 0, v.2)) ↔
      v ∈ axisSupportLift 1 d.support
    by_cases hv : v ∈ axisSupportLift 1 d.support
    · have hcfgFiber : fiber 1 cfg (v.1, 0, v.2) =
          fiber 1 d.configuration (v.1, 0, v.2) := by
        funext z
        exact carried_rebase_singleton_eq_on_support (H' := H) d hsep
          (v.1, z, v.2) hv
      have hnewFiber : fiber 1 H (v.1, 0, v.2) =
          fiber 1 H₀ (v.1, 0, v.2) := by
        funext z
        apply hlocal
        exact carried_selected_support_mem_nbhd2 d v hv
      rw [hcfgFiber, hnewFiber, ← d.supportLiftEq]
      exact Iff.rfl
    · have hcfgFiber : fiber 1 cfg (v.1, 0, v.2) =
          fiber 1 H (v.1, 0, v.2) := by
        funext z
        have hvz : (QuotientAddGroup.mk (axisPlanePoint 1 (v.1, z, v.2)) :
            AxisSquareTorus n Θ₁ Θ₂ 1) ∉ d.support := by
          simpa [axisPlanePoint, axisSupportLift] using hv
        exact carried_rebase_singleton_eq_of_outside_support (H' := H) d hsep
          (v.1, z, v.2) hvz
      rw [hcfgFiber]
      simp [hv]

end
end TiltedIsing.Impl.Sos

end
