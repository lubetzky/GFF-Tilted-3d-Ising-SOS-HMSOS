-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv
import TiltedIsing.Impl.Sos.CarriedInsertionTransport

/-! # Interface insertion component correspondences

The complete-history round trip uses the exact finite insertion carrier and the deletion
correspondence for both lower and third-stage defect states (the proof of Lemma 3.24 [`lem:interface-components`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

theorem interfaceBudgetAxisTwoDefect_heq_of_supported_values
    {H K : Cube → Bool} (hHK : H = K)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 H) (e : AxisTorusDefect n Θ₁ Θ₂ 2 K)
    (hs : d.support = e.support)
    (hv : ∀ c : Cube, axisPlanePoint 2 c ∈ axisSupportLift 2 d.support →
      d.configuration c = e.configuration c) : HEq d e := by
  subst K
  apply heq_of_eq
  apply sosGrouping_axisDefect_ext d e _ hs
  funext c
  by_cases hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.support
  · exact hv c hc
  · have he : axisPlanePoint 2 c ∉ axisSupportLift 2 e.support := hs ▸ hc
    exact (axisTorusDefect_eq_off_support d c hc).trans
      (axisTorusDefect_eq_off_support e c he).symm

theorem interfaceBudgetAxisTwoDefectCast_configuration
    {σ τ : Cube → Bool} (hστ : σ = τ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 σ) :
    (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hστ) d).configuration =
      d.configuration := by
  cases hστ
  rfl

theorem interfaceBudgetAxisTwoFamily_heq_of_stateMatches
    {H K : Cube → Bool} (hHK : H = K)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 H))
    (G : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 K))
    (hFG : ∀ d ∈ F, ∃ e ∈ G, HEq d e)
    (hGF : ∀ e ∈ G, ∃ d ∈ F, HEq d e) : HEq F G := by
  subst K
  apply heq_of_eq
  ext d
  constructor
  · intro hd
    obtain ⟨e, he, hde⟩ := hFG d hd
    exact (eq_of_heq hde).symm ▸ he
  · intro hd
    obtain ⟨e, he, hed⟩ := hGF d hd
    exact eq_of_heq hed ▸ he

theorem interfaceBudgetRebasedVertical_value_on_support
    (hNew : twoStepHistory n Θ₁ Θ₂ φ hφ)
    {old : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 2 old)
    (hLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
        old c = hNew.finalSurface c)
    (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.support) :
    (interfaceProposedRebasedVerticalDefect_of_localAgreement hNew d hLocal).configuration c =
      d.configuration c := by
  change rebaseAxisDefectPatch ({d} : Finset
      (AxisTorusDefect n Θ₁ Θ₂ 2 old))
      (sosPositiveLocality_singletonSeparated d) hNew.finalSurface c = d.configuration c
  exact rebaseAxisDefectPatch_eq_on_support {d}
    (sosPositiveLocality_singletonSeparated d) hNew.finalSurface d (by simp) c hc

theorem interfaceBudgetAxisTwoPatch_cast
    {σ τ : Cube → Bool} (hτσ : τ = σ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 τ))
    (hF : AxisDefectFamilySeparated F)
    (hG : AxisDefectFamilySeparated
      (F.map (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hτσ)).toEmbedding)) :
    combineAxisDefectFamily n Θ₁ Θ₂ 2 σ
        (F.map (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hτσ)).toEmbedding) hG =
      combineAxisDefectFamily n Θ₁ Θ₂ 2 τ F hF := by
  cases hτσ
  have hmap : F.map (Equiv.cast rfl).toEmbedding = F := by simp
  have hG' : AxisDefectFamilySeparated F := by simpa using hG
  calc
    combineAxisDefectFamily n Θ₁ Θ₂ 2 σ (F.map (Equiv.cast rfl).toEmbedding) hG =
        combineAxisDefectFamily n Θ₁ Θ₂ 2 σ F hG' :=
      sosGrouping_axisPatch_congr _ _ hG hG' hmap
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 2 σ F hF :=
      sosGrouping_axisPatch_congr _ _ hG' hF rfl

theorem interfaceBudgetAxisOnePatch_cast
    {σ τ : Cube → Bool} (hτσ : τ = σ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
    (hF : AxisDefectFamilySeparated F)
    (hG : AxisDefectFamilySeparated
      (F.map (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hτσ)).toEmbedding)) :
    combineAxisDefectFamily n Θ₁ Θ₂ 1 σ
        (F.map (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hτσ)).toEmbedding) hG =
      combineAxisDefectFamily n Θ₁ Θ₂ 1 τ F hF := by
  cases hτσ
  have hmap : F.map (Equiv.cast rfl).toEmbedding = F := by simp
  have hG' : AxisDefectFamilySeparated F := by simpa using hG
  calc
    combineAxisDefectFamily n Θ₁ Θ₂ 1 σ (F.map (Equiv.cast rfl).toEmbedding) hG =
        combineAxisDefectFamily n Θ₁ Θ₂ 1 σ F hG' :=
      sosGrouping_axisPatch_congr _ _ hG hG' hmap
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 1 σ F hF :=
      sosGrouping_axisPatch_congr _ _ hG' hF rfl

/-- Base vertices in a simultaneous insertion are exactly the disjoint union of the input
groups' base vertices. The equivalence retains each assigned footprint. -/
theorem interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (hLocal : ∀ a : InterfaceProposedVerticalIndex I G, ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 a.2.val.support) →
        (G a.1.1).history.lower.finalSurface c =
          (interfaceProposedLowerInsertedHistory I G hgroups).finalSurface c) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let J := interfaceProposedLowerIndexFinset I G
    let F := interfaceProposedLowerSosFamily I G
    let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
    ∃ e : (Σ i : {i // i ∈ I},
        InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects) ≃
        InterfaceBaseObject L V,
      (∀ d, interfaceBaseAssignedFootprint L V (e d) =
        interfaceBaseAssignedFootprint (G d.1.1).history.lower
          (G d.1.1).history.verticalDefects d.2) ∧
      (∀ C : (historyOverlapGraph L).ConnectedComponent,
        (e.symm (Sum.inl C)).1.1 =
          ((sosGrouping_insertedComponentEquiv J F hdisj).symm C).1.1) ∧
      (∀ a : InterfaceProposedVerticalIndex I G,
        (e.symm (Sum.inr ⟨interfaceProposedRebasedVerticalDefect_of_localAgreement
          L a.2.val (hLocal a), Finset.mem_image.mpr
          ⟨a, Finset.mem_univ _, rfl⟩⟩)).1 = a.1) := by
  classical
  dsimp only
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let L' := interfaceProposedLowerInsertedHistory I G hgroups
  let V' := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L' hLocal
  let eLower : {a // a ∈ J} ≃ (historyOverlapGraph L').ConnectedComponent := by
    change {a // a ∈ J} ≃
      (historyOverlapGraph (sosIndependentInsertedHistory J F hdisj)).ConnectedComponent
    exact sosGrouping_insertedComponentEquiv J F hdisj
  have hLowerComponentMem (i : {i // i ∈ I})
      (C : (historyOverlapGraph (G i.1).history.lower).ConnectedComponent) :
      C ∈ interfaceProposedLowerComponentFinset (G i.1) := by
    letI : Fintype (HistoryDefect (G i.1).history.lower) := Fintype.ofFinite _
    obtain ⟨d, rfl⟩ := C.exists_rep
    unfold interfaceProposedLowerComponentFinset
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  have hIndexMem (i : {i // i ∈ I})
      (C : (historyOverlapGraph (G i.1).history.lower).ConnectedComponent) :
      (⟨i.1, C⟩ : Σ j, (historyOverlapGraph (G j).history.lower).ConnectedComponent) ∈ J := by
    simp [J, interfaceProposedLowerIndexFinset, i.2, hLowerComponentMem i C]
  let rebase (a : InterfaceProposedVerticalIndex I G) :=
    interfaceProposedRebasedVerticalDefect_of_localAgreement L' a.2.val (hLocal a)
  let f : (Σ i : {i // i ∈ I},
      InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects) →
      InterfaceBaseObject L' V' := fun d =>
    match d.2 with
    | Sum.inl C => Sum.inl (eLower ⟨⟨d.1.1, C⟩, hIndexMem d.1 C⟩)
    | Sum.inr δ => Sum.inr ⟨rebase ⟨d.1, δ⟩, by
        change rebase ⟨d.1, δ⟩ ∈ V'
        exact Finset.mem_image.mpr ⟨⟨d.1, δ⟩, Finset.mem_univ _, rfl⟩⟩
  have hfoot (d : Σ i : {i // i ∈ I},
      InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects) :
    interfaceBaseAssignedFootprint L' V' (f d) =
        interfaceBaseAssignedFootprint (G d.1.1).history.lower
          (G d.1.1).history.verticalDefects d.2 := by
    rcases d with ⟨i, obj⟩
    cases obj with
    | inl C =>
        change historyFootprint L' (eLower ⟨⟨i.1, C⟩, hIndexMem i C⟩) =
          historyFootprint (G i.1).history.lower C
        have hE : eLower ⟨⟨i.1, C⟩, hIndexMem i C⟩ =
            sosGrouping_insertedComponent J F hdisj ⟨⟨i.1, C⟩, hIndexMem i C⟩ := rfl
        rw [hE]
        simpa [J, F, hdisj, L', interfaceProposedLowerInsertedHistory,
          interfaceProposedLowerSosFamily, interfaceProposedLowerSosComponent,
          sosIndependentHistoryComponentFootprint] using
          sosGrouping_insertedComponent_rawFootprint J F hdisj
            ⟨⟨i.1, C⟩, hIndexMem i C⟩
    | inr δ =>
        dsimp [f, interfaceBaseAssignedFootprint]
        change axisReferenceFootprint 2 φ.1
          (nbhd2 (axisSupportLift 2 (rebase ⟨i, δ⟩).support)) =
          axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 δ.val.support))
        rw [interfaceProposedRebasedVerticalDefect_of_localAgreement_support
          L' δ.val (hLocal ⟨i, δ⟩)]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      rcases a with ⟨ia, da⟩
      rcases b with ⟨ib, db⟩
      cases da with
      | inl Ca =>
        cases db with
        | inl Cb =>
          have hcomp := Sum.inl.inj hab
          have hidx := eLower.injective hcomp
          have hpair := congrArg Subtype.val hidx
          have hi : ia = ib := Subtype.ext (congrArg Sigma.fst hpair)
          cases hi
          have hC : Ca = Cb := by
            cases hpair
            rfl
          exact Sigma.ext rfl (heq_of_eq
            (congrArg Sum.inl hC))
        | inr db => cases hab
      | inr da =>
        cases db with
        | inl Cb => cases hab
        | inr db =>
          have hstate : rebase ⟨ia, da⟩ = rebase ⟨ib, db⟩ :=
            congrArg Subtype.val (Sum.inr.inj hab)
          have hs : da.val.support = db.val.support := by
            calc
              da.val.support = (rebase ⟨ia, da⟩).support := by
                symm
                exact interfaceProposedRebasedVerticalDefect_of_localAgreement_support
                  L' da.val (hLocal ⟨ia, da⟩)
              _ = (rebase ⟨ib, db⟩).support := congrArg AxisTorusDefect.support hstate
              _ = db.val.support :=
                interfaceProposedRebasedVerticalDefect_of_localAgreement_support
                  L' db.val (hLocal ⟨ib, db⟩)
          by_cases hij : ia = ib
          · cases hij
            have hv : ∀ c : Cube,
                axisPlanePoint 2 c ∈ axisSupportLift 2 da.val.support →
                  da.val.configuration c = db.val.configuration c := by
              intro c hc
              have hca := interfaceBudgetRebasedVertical_value_on_support L' da.val
                (hLocal ⟨ia, da⟩) c hc
              have hc' : axisPlanePoint 2 c ∈ axisSupportLift 2 db.val.support := by
                rw [← hs]
                exact hc
              have hcb := interfaceBudgetRebasedVertical_value_on_support L' db.val
                (hLocal ⟨ia, db⟩) c hc'
              calc
                da.val.configuration c = (rebase ⟨ia, da⟩).configuration c := hca.symm
                _ = (rebase ⟨ia, db⟩).configuration c :=
                  congrArg (fun z => z.configuration c) hstate
                _ = db.val.configuration c := hcb
            have hde := interfaceBudgetAxisTwoDefect_heq_of_supported_values rfl
              da.val db.val hs hv
            exact Sigma.ext rfl (heq_of_eq
              (congrArg Sum.inr (Subtype.ext (eq_of_heq hde))))
          · have hneq : da.val.support.Nonempty := by
              exact (G ia.1).history.verticalNonempty da.val da.property
            have hfootA : interfaceBaseAssignedFootprint (G ia.1).history.lower
                (G ia.1).history.verticalDefects (Sum.inr da) ⊆
                  interfaceProposedGroupFootprint (G ia.1) :=
              interfaceProposedGroup_verticalFootprint_subset (G ia.1) da
            have hfootB : interfaceBaseAssignedFootprint (G ib.1).history.lower
                (G ib.1).history.verticalDefects (Sum.inr db) ⊆
                  interfaceProposedGroupFootprint (G ib.1) :=
              interfaceProposedGroup_verticalFootprint_subset (G ib.1) db
            have hnonempty := axisReferenceFootprint_nonempty 2 φ.1 hφ.2.2
              (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ (Classical.choose φ.2) φ.1
                (Classical.choose_spec φ.2) 2)
              (axisSupportLift 2 da.val.support)
              (axisSupportLift_nonempty 2 da.val.support hneq)
            obtain ⟨q, hq⟩ := hnonempty
            have hqa : q ∈ interfaceBaseAssignedFootprint (G ia.1).history.lower
                (G ia.1).history.verticalDefects (Sum.inr da) := by
              change q ∈ axisReferenceFootprint 2 φ.1
                (nbhd2 (axisSupportLift 2 da.val.support))
              exact hq
            have hqb : q ∈ interfaceBaseAssignedFootprint (G ib.1).history.lower
                (G ib.1).history.verticalDefects (Sum.inr db) := by
              change q ∈ axisReferenceFootprint 2 φ.1
                (nbhd2 (axisSupportLift 2 db.val.support))
              rw [← hs]
              exact hq
            have hij' : ia.1 ≠ ib.1 := by
              intro heq
              exact hij (Subtype.ext heq)
            have hdis := hgroups ia.1 ia.2 ib.1 ib.2 hij'
            have hqA : q ∈ interfaceProposedGroupFootprint (G ia.1) := hfootA hqa
            have hqB : q ∈ interfaceProposedGroupFootprint (G ib.1) := hfootB hqb
            exact False.elim ((Set.disjoint_left.mp hdis) hqA hqB)
    · intro d
      cases d with
      | inl C =>
          obtain ⟨a, ha⟩ := eLower.surjective C
          rcases a with ⟨⟨i, C₀⟩, hmem⟩
          have hmem' : i ∈ I ∧ C₀ ∈ interfaceProposedLowerComponentFinset (G i) := by
            simpa [J, interfaceProposedLowerIndexFinset] using hmem
          refine ⟨⟨⟨i, hmem'.1⟩, Sum.inl C₀⟩, ?_⟩
          apply congrArg Sum.inl
          exact ha
      | inr dV =>
          have hmem : dV.1 ∈ Finset.univ.image rebase := by
            change dV.1 ∈ V'
            exact dV.property
          have hmem' := Finset.mem_image.mp hmem
          obtain ⟨a, -, ha⟩ := hmem'
          refine ⟨⟨a.1, Sum.inr a.2⟩, ?_⟩
          apply congrArg Sum.inr
          apply Subtype.ext
          exact ha
  let e := Equiv.ofBijective f hf
  have hGroupIndex (C : (historyOverlapGraph L').ConnectedComponent) :
      (e.symm (Sum.inl C)).1.1 = (eLower.symm C).1.1 := by
    obtain ⟨a, ha⟩ := eLower.surjective C
    rcases a with ⟨⟨j, D⟩, hJ⟩
    have hmem : j ∈ I ∧ D ∈ interfaceProposedLowerComponentFinset (G j) := by
      simpa [J, interfaceProposedLowerIndexFinset] using hJ
    let source : Σ i : {i // i ∈ I},
        InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects :=
      ⟨⟨j, hmem.1⟩, Sum.inl D⟩
    have heq : e source = Sum.inl C := by
      change Sum.inl (eLower ⟨⟨j, D⟩, hJ⟩) = Sum.inl C
      exact congrArg Sum.inl ha
    have hpre : source = e.symm (Sum.inl C) :=
      e.injective (heq.trans (e.apply_symm_apply (Sum.inl C)).symm)
    have hindex : j = (eLower.symm C).1.1 := by
      have haEq : (⟨⟨j, D⟩, hJ⟩ : {a // a ∈ J}) = eLower.symm C := by
        apply eLower.injective
        exact ha.trans (eLower.apply_symm_apply C).symm
      exact congrArg (fun z : {a // a ∈ J} => z.1.1) haEq
    calc
      (e.symm (Sum.inl C)).1.1 = j := by
        simpa [source] using (congrArg (fun z => z.1.1) hpre).symm
      _ = (eLower.symm C).1.1 := hindex
  have hVerticalIndex (a : InterfaceProposedVerticalIndex I G) :
      (e.symm (Sum.inr ⟨rebase a, Finset.mem_image.mpr
        ⟨a, Finset.mem_univ _, rfl⟩⟩)).1 = a.1 := by
    let source : Σ i : {i // i ∈ I},
        InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects :=
      ⟨a.1, Sum.inr a.2⟩
    have hmap : e source = Sum.inr ⟨rebase a,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩ := by
      rfl
    have hinv := e.symm_apply_apply source
    rw [hmap] at hinv
    exact congrArg Sigma.fst hinv
  exact ⟨e, hfoot, hGroupIndex, hVerticalIndex⟩

/-- Disjoint connected input groups remain exactly the connected components of their inserted
base overlap graph. -/
noncomputable def interfaceBudgetInsertedBaseComponentsEquiv
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    {i // i ∈ I} ≃ (interfaceBaseOverlapGraph L V).ConnectedComponent := by
  classical
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let e := Classical.choose (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  have hfoot := (Classical.choose_spec
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).1
  have hGroupsConnected (i : {i // i ∈ I}) :
      (interfaceBaseOverlapGraph (G i.1).history.lower
        (G i.1).history.verticalDefects).Connected :=
    interfaceBudgetGroup_baseGraph_connected (G i.1)
  let owner (d : InterfaceBaseObject L V) : {i // i ∈ I} := (e.symm d).1
  have hOwnerAdj (a b : InterfaceBaseObject L V)
      (hab : (interfaceBaseOverlapGraph L V).Adj a b) : owner a = owner b := by
    by_contra hne
    obtain ⟨q, hqa, hqb⟩ := hab.2
    let ta := e.symm a
    let tb := e.symm b
    have hqa' : q ∈ interfaceBaseAssignedFootprint (G ta.1.1).history.lower
        (G ta.1.1).history.verticalDefects ta.2 := by
      have hqaE : q ∈ interfaceBaseAssignedFootprint L V (e ta) := by
        simpa [ta] using hqa
      rw [hfoot ta] at hqaE
      exact hqaE
    have hqb' : q ∈ interfaceBaseAssignedFootprint (G tb.1.1).history.lower
        (G tb.1.1).history.verticalDefects tb.2 := by
      have hqbE : q ∈ interfaceBaseAssignedFootprint L V (e tb) := by
        simpa [tb] using hqb
      rw [hfoot tb] at hqbE
      exact hqbE
    have hdis := hgroups ta.1.1 ta.1.2 tb.1.1 tb.1.2 (by
      intro heq
      apply hne
      exact Subtype.ext heq)
    exact False.elim ((Set.disjoint_left.mp
      (interfaceProposedGroups_assignedFootprints_disjoint
        (G ta.1.1) (G tb.1.1) hdis ta.2 tb.2)) hqa' hqb')
  have hOwnerReachable (a b : InterfaceBaseObject L V)
      (hab : (interfaceBaseOverlapGraph L V).Reachable a b) : owner a = owner b := by
    obtain ⟨p⟩ := hab
    induction p with
    | nil => rfl
    | @cons a b c hab p ih => exact (hOwnerAdj a b hab).trans ih
  let fiber (i : {i // i ∈ I}) : Set (InterfaceBaseObject L V) :=
    {d | owner d = i}
  let groupHom (i : {i // i ∈ I}) :
      interfaceBaseOverlapGraph (G i.1).history.lower
        (G i.1).history.verticalDefects →g interfaceBaseOverlapGraph L V := {
    toFun := fun d => e ⟨i, d⟩
    map_rel' := by
      intro a b hab
      change e ⟨i, a⟩ ≠ e ⟨i, b⟩ ∧
        (interfaceBaseAssignedFootprint L V (e ⟨i, a⟩) ∩
          interfaceBaseAssignedFootprint L V (e ⟨i, b⟩)).Nonempty
      refine ⟨?_, ?_⟩
      · intro heq
        have htag := e.injective heq
        have hab' : a = b := by
          cases htag
          rfl
        exact hab.1 hab'
      · rw [hfoot ⟨i, a⟩, hfoot ⟨i, b⟩]
        exact hab.2
  }
  have hFiberReachable (i : {i // i ∈ I})
      (a b : InterfaceBaseObject L V)
      (ha : owner a = i) (hb : owner b = i) :
      (interfaceBaseOverlapGraph L V).Reachable a b := by
    rcases htagA : e.symm a with ⟨j, x⟩
    have hji : j = i := by
      change (e.symm a).1 = i at ha
      rw [htagA] at ha
      exact ha
    cases hji
    rcases htagB : e.symm b with ⟨k, y⟩
    have hki : k = i := by
      change (e.symm b).1 = i at hb
      rw [htagB] at hb
      exact hb
    cases hki
    have ha' : e ⟨i, x⟩ = a := by
      have h := e.apply_symm_apply a
      rw [htagA] at h
      exact h
    have hb' : e ⟨i, y⟩ = b := by
      have h := e.apply_symm_apply b
      rw [htagB] at h
      exact h
    obtain ⟨p⟩ := (hGroupsConnected i).preconnected x y
    have hpath := (p.map (groupHom i)).reachable
    change (interfaceBaseOverlapGraph L V).Reachable
      (e ⟨i, x⟩) (e ⟨i, y⟩) at hpath
    rw [ha', hb'] at hpath
    exact hpath
  let root (i : {i // i ∈ I}) :
      InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects :=
    Classical.choose (G i.1).component.exists_rep
  let component (i : {i // i ∈ I}) : (interfaceBaseOverlapGraph L V).ConnectedComponent :=
    (interfaceBaseOverlapGraph L V).connectedComponentMk (e ⟨i, root i⟩)
  have hComponentInjective : Function.Injective component := by
    intro i j hij
    have hreach := SimpleGraph.ConnectedComponent.exact hij
    have howner := hOwnerReachable _ _ hreach
    simpa [component, owner] using howner
  have hComponentSurjective : Function.Surjective component := by
    intro C
    obtain ⟨d, hd⟩ := C.exists_rep
    let i := owner d
    have hdi : owner d = i := rfl
    have hri : owner (e ⟨i, root i⟩) = i := by simp [owner]
    have hpath := hFiberReachable i d (e ⟨i, root i⟩) hdi hri
    have heq := SimpleGraph.ConnectedComponent.sound hpath
    have hroot : component i = C := by
      calc
        component i = (interfaceBaseOverlapGraph L V).connectedComponentMk
            (e ⟨i, root i⟩) := rfl
        _ = (interfaceBaseOverlapGraph L V).connectedComponentMk d := heq.symm
        _ = C := hd
    exact ⟨i, hroot⟩
  exact Equiv.ofBijective component ⟨hComponentInjective, hComponentSurjective⟩

/-- Inserting all lower connected components of one proposed group recovers its lower history.
This is the lower-stage uniqueness step used when isolating a group after simultaneous
insertion. -/
theorem interfaceBudgetGroupLowerHistory_eq_insertedComponents
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    let I := interfaceProposedLowerComponentFinset G
    let X := interfaceProposedLowerSosComponent G
    let hd : ∀ C ∈ I, ∀ D ∈ I, C ≠ D →
      Disjoint (sosIndependentHistoryComponentFootprint (X C))
        (sosIndependentHistoryComponentFootprint (X D)) := by
      intro C hC D hD hne
      exact historyFootprint_disjoint G.history.lower C D hne
    sosIndependentInsertedHistory I X hd = G.history.lower := by
  classical
  dsimp only
  let I := interfaceProposedLowerComponentFinset G
  let X := interfaceProposedLowerSosComponent G
  let hd : ∀ C ∈ I, ∀ D ∈ I, C ≠ D →
      Disjoint (sosIndependentHistoryComponentFootprint (X C))
        (sosIndependentHistoryComponentFootprint (X D)) := by
    intro C hC D hD hne
    exact historyFootprint_disjoint G.history.lower C D hne
  let e := sosGrouping_insertedComponentEquiv I X hd
  let H := sosIndependentInsertedHistory I X hd
  have hstate (i : {C // C ∈ I}) :
      (sosGrouping_componentHistory H
        (sosGrouping_insertedComponent I X hd i)).1 =
        (sosGrouping_componentHistory G.history.lower i.1).1 := by
    change sosGrouping_insertedRestriction I X hd i =
      (sosGrouping_componentHistory G.history.lower i.1).1
    rw [sosGrouping_insertedRestriction_eq]
    rfl
  apply sosGrouping_history_eq_of_componentMatches H G.history.lower
  · intro C
    obtain ⟨i, hi⟩ := e.surjective C
    refine ⟨i.1, ?_⟩
    calc
      (sosGrouping_componentHistory H C).1 =
          (sosGrouping_componentHistory H (e i)).1 := by rw [hi]
      _ = (sosGrouping_componentHistory G.history.lower i.1).1 := hstate i
  · intro C
    have hC : C ∈ I := by
      letI : Fintype (HistoryDefect G.history.lower) := Fintype.ofFinite _
      unfold I interfaceProposedLowerComponentFinset
      rcases C.exists_rep with ⟨d, hd⟩
      exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, hd⟩
    let i : {C // C ∈ I} := ⟨C, hC⟩
    refine ⟨e i, ?_⟩
    exact (hstate i).symm

/-- Every vertex in an inserted base component has the same input group label as its root. -/
theorem interfaceBudgetInsertedBaseComponent_owner
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I}) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    ∀ d : InterfaceBaseObject L V,
      d ∈ (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i).supp →
        ((Classical.choose
          (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).symm d).1 = i := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let e := Classical.choose
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  let hfoot := (Classical.choose_spec
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).1
  let root (j : {j // j ∈ I}) :
      InterfaceBaseObject (G j.1).history.lower (G j.1).history.verticalDefects :=
    Classical.choose (G j.1).component.exists_rep
  have hOwnerAdj (a b : InterfaceBaseObject L V)
      (hab : (interfaceBaseOverlapGraph L V).Adj a b) :
      (e.symm a).1 = (e.symm b).1 := by
    by_contra hne
    obtain ⟨_, ⟨q, hqa, hqb⟩⟩ := hab
    let ta := e.symm a
    let tb := e.symm b
    have hqa' : q ∈ interfaceBaseAssignedFootprint
        (G ta.1.1).history.lower (G ta.1.1).history.verticalDefects ta.2 := by
      have hqaE : q ∈ interfaceBaseAssignedFootprint L V (e ta) := by
        simpa [ta] using hqa
      rw [hfoot ta] at hqaE
      exact hqaE
    have hqb' : q ∈ interfaceBaseAssignedFootprint
        (G tb.1.1).history.lower (G tb.1.1).history.verticalDefects tb.2 := by
      have hqbE : q ∈ interfaceBaseAssignedFootprint L V (e tb) := by
        simpa [tb] using hqb
      rw [hfoot tb] at hqbE
      exact hqbE
    have hdis := hgroups ta.1.1 ta.1.2 tb.1.1 tb.1.2 (by
      intro heq
      apply hne
      exact Subtype.ext heq)
    exact False.elim ((Set.disjoint_left.mp
      (interfaceProposedGroups_assignedFootprints_disjoint
        (G ta.1.1) (G tb.1.1) hdis ta.2 tb.2)) hqa' hqb')
  have hOwnerReachable (a b : InterfaceBaseObject L V)
      (hab : (interfaceBaseOverlapGraph L V).Reachable a b) :
      (e.symm a).1 = (e.symm b).1 := by
    obtain ⟨p⟩ := hab
    induction p with
    | nil => rfl
    | @cons a b c hab p ih => exact (hOwnerAdj a b hab).trans ih
  intro d hd
  let r := e ⟨i, root i⟩
  have hrd : r ∈ (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i).supp := by
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    rfl
  have hcomp :
      (interfaceBaseOverlapGraph L V).connectedComponentMk d =
        (interfaceBaseOverlapGraph L V).connectedComponentMk r := by
    calc
      _ = interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hd
      _ = _ := ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hrd).symm
  have hreach := SimpleGraph.ConnectedComponent.exact hcomp
  have howner := hOwnerReachable d r hreach
  have hroot : (e.symm r).1 = i := by simp [r, root]
  exact howner.trans hroot

/-- Every base object supplied by one input group belongs to that group's inserted base
component. The input group graph is connected and insertion preserves every assigned footprint. -/
theorem interfaceBudgetInsertedBaseObject_mem_groupComponent
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I})
    (d : InterfaceBaseObject (G i.1).history.lower (G i.1).history.verticalDefects) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let e := Classical.choose (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
    e ⟨i, d⟩ ∈ (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i).supp := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let e := Classical.choose
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  let hfoot := (Classical.choose_spec
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).1
  let root (j : {j // j ∈ I}) :
      InterfaceBaseObject (G j.1).history.lower (G j.1).history.verticalDefects :=
    Classical.choose (G j.1).component.exists_rep
  have hConnected :
      (interfaceBaseOverlapGraph (G i.1).history.lower
        (G i.1).history.verticalDefects).Connected :=
    interfaceBudgetGroup_baseGraph_connected (G i.1)
  let f : interfaceBaseOverlapGraph (G i.1).history.lower
      (G i.1).history.verticalDefects →g interfaceBaseOverlapGraph L V := {
    toFun := fun x => e ⟨i, x⟩
    map_rel' := by
      intro a b hab
      change e ⟨i, a⟩ ≠ e ⟨i, b⟩ ∧
        (interfaceBaseAssignedFootprint L V (e ⟨i, a⟩) ∩
          interfaceBaseAssignedFootprint L V (e ⟨i, b⟩)).Nonempty
      refine ⟨?_, ?_⟩
      · intro heq
        have htag := e.injective heq
        have hab' : a = b := by cases htag; rfl
        exact hab.1 hab'
      · rw [hfoot ⟨i, a⟩, hfoot ⟨i, b⟩]
        exact hab.2
  }
  have hpath := (hConnected.preconnected
    (Classical.choose (G i.1).component.exists_rep) d).map f
  apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
  change (interfaceBaseOverlapGraph L V).connectedComponentMk (e ⟨i, d⟩) =
    (interfaceBaseOverlapGraph L V).connectedComponentMk
      (e ⟨i, Classical.choose (G i.1).component.exists_rep⟩)
  obtain ⟨p⟩ := hpath
  have hreach : (interfaceBaseOverlapGraph L V).Reachable
      (e ⟨i, Classical.choose (G i.1).component.exists_rep⟩) (e ⟨i, d⟩) := by
    simpa [f] using p.reachable
  exact (SimpleGraph.ConnectedComponent.sound hreach).symm

/-- The component of an inserted vertex is indexed by the owner recovered by the object
equivalence. -/
theorem interfaceBudgetInsertedBaseComponent_eq_owner
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (d : InterfaceBaseObject
      (interfaceProposedLowerInsertedHistory I G hgroups)
      (interfaceProposedRebasedVerticalFamily_of_localAgreement I G
        (interfaceProposedLowerInsertedHistory I G hgroups)
        (interfaceProposedInsertedLower_localAgreement I G hgroups))) :
    let e := Classical.choose (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups
      (interfaceProposedInsertedLower_localAgreement I G hgroups))
    (interfaceBaseOverlapGraph (interfaceProposedLowerInsertedHistory I G hgroups)
      (interfaceProposedRebasedVerticalFamily_of_localAgreement I G
        (interfaceProposedLowerInsertedHistory I G hgroups)
        (interfaceProposedInsertedLower_localAgreement I G hgroups))).connectedComponentMk d =
      interfaceBudgetInsertedBaseComponentsEquiv I G hgroups (e.symm d).1 := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let e := Classical.choose
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  let eGroups := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups
  obtain ⟨i, hi⟩ := eGroups.surjective
    ((interfaceBaseOverlapGraph L V).connectedComponentMk d)
  have hd : d ∈ (eGroups i).supp := by
    rw [hi]
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have howner := interfaceBudgetInsertedBaseComponent_owner I G hgroups i d hd
  calc
    (interfaceBaseOverlapGraph L V).connectedComponentMk d = eGroups i := hi.symm
    _ = eGroups (e.symm d).1 := congrArg eGroups howner.symm

/-- An inserted vertical state in a specified base component survives deletion with its support
and supported values unchanged. This is the explicit-component form of the deletion state map. -/
theorem interfaceBudgetIsolatedVerticalDefect_of_source_in_component
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (d : ↥X.verticalDefects)
    (hC : (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d) = C) :
    ∃ e : ↥(interfaceBudgetIsolatedHistory X C).verticalDefects,
      e.1.support = d.1.support ∧
      ∀ c : Cube, axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support →
        e.1.configuration c = d.1.configuration c := by
  classical
  let keep := fun D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent =>
    D = C
  have hdRetained : d.1 ∈ interfaceRetainedVerticalDefects X keep := by
    apply Finset.mem_filter.mpr
    exact ⟨d.2, ⟨d.2, hC⟩⟩
  let r : ↥(interfaceRetainedVerticalDefects X keep) := ⟨d.1, hdRetained⟩
  let q := interfaceComponents_rebasedRetainedVerticalDefect X keep r
  have hqMember : q ∈ interfaceComponents_rebasedRetainedVerticalFamily X keep := by
    change q ∈ (interfaceRetainedVerticalDefects X keep).attach.image
      (interfaceComponents_rebasedRetainedVerticalDefect X keep)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
  let Y := interfaceBudgetIsolatedHistory X C
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X keep)
  have hfinal : Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    hdata.2.2.2.1
  have hvertical : HEq Y.verticalDefects
      (interfaceComponents_rebasedRetainedVerticalFamily X keep) := hdata.2.2.2.2.1
  let hCast := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hfinal.symm
  have hcastFamily := interfaceBudgetFinsetMapCast_heq hfinal.symm
    (interfaceComponents_rebasedRetainedVerticalFamily X keep)
  have hfamilyCast : HEq Y.verticalDefects
      ((interfaceComponents_rebasedRetainedVerticalFamily X keep).map
        (Equiv.cast hCast).toEmbedding) := hvertical.trans hcastFamily
  have hfamilyEq : Y.verticalDefects =
      (interfaceComponents_rebasedRetainedVerticalFamily X keep).map
        (Equiv.cast hCast).toEmbedding := eq_of_heq hfamilyCast
  let qY := Equiv.cast hCast q
  have hqY : qY ∈ Y.verticalDefects := by
    rw [hfamilyEq]
    exact Finset.mem_map.mpr ⟨q, hqMember, rfl⟩
  refine ⟨⟨qY, hqY⟩, ?_, ?_⟩
  · change qY.support = d.1.support
    rw [interfaceAxisDefectCast_supportConfiguration hfinal.symm q]
    exact interfaceComponents_rebasedRetainedVerticalDefect_support X keep r
  · intro c hc
    change qY.configuration c = d.1.configuration c
    rw [interfaceBudgetAxisTwoDefectCast_configuration hfinal.symm q]
    exact interfaceComponents_rebasedRetainedVerticalDefect_eq_on_support X keep r c hc

/-- The lower component of an inserted vertex retains its input group index. -/
theorem interfaceBudgetInsertedLowerComponent_groupIndex
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    let J := interfaceProposedLowerIndexFinset I G
    let F := interfaceProposedLowerSosFamily I G
    let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    ∀ C : (historyOverlapGraph L).ConnectedComponent,
      ((Classical.choose
        (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).symm
          (Sum.inl C)).1.1 =
        ((sosGrouping_insertedComponentEquiv J F hdisj).symm C).1.1 := by
  classical
  dsimp only
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let eLower : {a // a ∈ J} ≃ (historyOverlapGraph L).ConnectedComponent :=
    sosGrouping_insertedComponentEquiv J F hdisj
  let eObj := Classical.choose
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  exact (Classical.choose_spec
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).2.1

/-- The full inserted base component containing a lower vertex is the component indexed by the
same input group as that lower vertex. This combines the lower graph insertion correspondence
with the full overlap graph component correspondence. -/
theorem interfaceBudgetInsertedLowerBaseComponent_eq_groupComponent
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (C : (historyOverlapGraph (interfaceProposedLowerInsertedHistory I G hgroups)).ConnectedComponent)
    (i : {i // i ∈ I})
    (hownerIndex : ((sosGrouping_insertedComponentEquiv
      (interfaceProposedLowerIndexFinset I G)
      (interfaceProposedLowerSosFamily I G)
      (interfaceProposedLowerSosFamily_separated I G hgroups)).symm C).1.1 = i.1) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let J := interfaceProposedLowerIndexFinset I G
    let F := interfaceProposedLowerSosFamily I G
    let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
    (interfaceBaseOverlapGraph L V).connectedComponentMk (Sum.inl C) =
      interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let eLower : {a // a ∈ J} ≃ (historyOverlapGraph L).ConnectedComponent :=
    sosGrouping_insertedComponentEquiv J F hdisj
  let eObjects := Classical.choose
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  let eGroups := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups
  let d : InterfaceBaseObject L V := Sum.inl C
  let j : ι := (eLower.symm C).1.1
  obtain ⟨k, hk⟩ := eGroups.surjective
    ((interfaceBaseOverlapGraph L V).connectedComponentMk d)
  have hd : d ∈ (eGroups k).supp := by
    rw [hk]
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have howner := interfaceBudgetInsertedBaseComponent_owner I G hgroups k d hd
  have hindex' := interfaceBudgetInsertedLowerComponent_groupIndex I G hgroups C
  have hji : j = i.1 := hownerIndex
  have hkj : k.1 = j := by
    calc
      k.1 = (eObjects.symm d).1.1 := by
        have h := congrArg (fun z : {i // i ∈ I} => z.1) howner
        exact h.symm
      _ = (eLower.symm C).1.1 := hindex'
  have hke : k = i := Subtype.ext (hkj.trans hji)
  calc
    (interfaceBaseOverlapGraph L V).connectedComponentMk d = eGroups k := hk.symm
    _ = eGroups i := congrArg eGroups hke

/-- The lower deletion selector retains exactly the lower components whose inserted SOS label
belongs to the chosen input group. This is the lower-stage owner identity used by the support and
value comparison below. -/
theorem interfaceBudgetInsertedLowerComponent_selected_iff
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I})
    (C : (historyOverlapGraph (interfaceProposedLowerInsertedHistory I G hgroups)).ConnectedComponent) :
    let eLower :
      {a // a ∈ interfaceProposedLowerIndexFinset I G} ≃
        (historyOverlapGraph (interfaceProposedLowerInsertedHistory I G hgroups)).ConnectedComponent :=
      sosGrouping_insertedComponentEquiv
        (interfaceProposedLowerIndexFinset I G)
        (interfaceProposedLowerSosFamily I G)
        (interfaceProposedLowerSosFamily_separated I G hgroups)
    interfaceComponents_keepLower
        (interfaceProposedCompleteHistory_of_localAgreement I G hgroups
          (interfaceProposedLowerInsertedHistory I G hgroups)
          (interfaceProposedInsertedLower_localAgreement I G hgroups))
        (fun D => D = interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i) C ↔
      ∃ a : {a // a ∈ interfaceProposedLowerIndexFinset I G},
        C = eLower a ∧ a.1.1 = i.1 := by
  classical
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let eLower : {a // a ∈ J} ≃ (historyOverlapGraph L).ConnectedComponent :=
    sosGrouping_insertedComponentEquiv J F hdisj
  let eGroups := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups
  let keep := fun D : (interfaceBaseOverlapGraph L V).ConnectedComponent => D = eGroups i
  change interfaceComponents_keepLower H keep C ↔
    ∃ a : {a // a ∈ J}, C = eLower a ∧ a.1.1 = i.1
  constructor
  · intro hkeep
    let a := eLower.symm C
    have ha : a.1.1 ∈ I := (Finset.mem_sigma.mp a.2).1
    let owner : {j // j ∈ I} := ⟨a.1.1, ha⟩
    have hindex : (eLower.symm C).1.1 = owner.1 := rfl
    have hbase := interfaceBudgetInsertedLowerBaseComponent_eq_groupComponent
      I G hgroups C owner hindex
    change (interfaceBaseOverlapGraph L V).connectedComponentMk (Sum.inl C) = eGroups i at hkeep
    change (interfaceBaseOverlapGraph L V).connectedComponentMk (Sum.inl C) = eGroups owner at hbase
    have howner : owner = i := eGroups.injective (hbase.symm.trans hkeep)
    refine ⟨a, (eLower.apply_symm_apply C).symm, ?_⟩
    simpa [owner] using congrArg Subtype.val howner
  · rintro ⟨a, hC, hindex⟩
    have ha : a.1.1 ∈ I := (Finset.mem_sigma.mp a.2).1
    let owner : {j // j ∈ I} := ⟨a.1.1, ha⟩
    have howner : owner = i := Subtype.ext hindex
    have hindex' : (eLower.symm C).1.1 = owner.1 := by
      calc
        (eLower.symm C).1.1 = (eLower.symm (eLower a)).1.1 :=
          congrArg (fun z : {j // j ∈ J} => z.1.1) (congrArg eLower.symm hC)
        _ = a.1.1 := congrArg (fun z : {j // j ∈ J} => z.1.1)
          (eLower.symm_apply_apply a)
        _ = owner.1 := rfl
    have hbase := interfaceBudgetInsertedLowerBaseComponent_eq_groupComponent
      I G hgroups C owner hindex'
    change (interfaceBaseOverlapGraph L V).connectedComponentMk (Sum.inl C) = eGroups i
    rw [hbase, howner]

/-- The lower outer family selected by an inserted base component is exactly the outer family
of its input group. -/
theorem interfaceBudgetInsertedGroup_selectedOuter_eq
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I}) :
    let J := interfaceProposedLowerIndexFinset I G
    let X := interfaceProposedLowerSosFamily I G
    let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L
      (interfaceProposedInsertedLower_localAgreement I G hgroups)
    sosSelectedOuterSubfamily L (interfaceComponents_keepLower H
      (fun D => D = interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i)) =
      (G i.1).history.lower.outerDefects := by
  classical
  dsimp only
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let keep := fun D : (interfaceBaseOverlapGraph L
      (interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal)).ConnectedComponent =>
    D = interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
  let keepLower := interfaceComponents_keepLower H keep
  let eLower : {a // a ∈ J} ≃ (historyOverlapGraph L).ConnectedComponent :=
    sosGrouping_insertedComponentEquiv J F hdisj
  let label := sosGrouping_insertedLabelEquiv J F hdisj
  ext d
  constructor
  · intro hd
    obtain ⟨hdL, hdL', hkeep⟩ := Finset.mem_filter.mp hd
    have hOuterUnion := interfaceProposedLowerInsertedHistory_outer_eq I G hgroups
    rw [hOuterUnion] at hdL
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hdL
    let Cj := (historyOverlapGraph (G j).history.lower).connectedComponentMk
      (Sum.inl (⟨d, hdj⟩ : HistoryOuterDefect (G j).history.lower))
    have hCj : Cj ∈ interfaceProposedLowerComponentFinset (G j) := by
      letI : Fintype (HistoryDefect (G j).history.lower) := Fintype.ofFinite _
      unfold Cj interfaceProposedLowerComponentFinset
      exact Finset.mem_image.mpr ⟨Sum.inl ⟨d, hdj⟩, Finset.mem_univ _, rfl⟩
    let aVal : Σ k, (historyOverlapGraph (G k).history.lower).ConnectedComponent := ⟨j, Cj⟩
    have haJ : aVal ∈ J := by
      simp [aVal, J, interfaceProposedLowerIndexFinset, hj, hCj]
    let a : {a // a ∈ J} := ⟨aVal, haJ⟩
    have hdLocal : d ∈ (sosIndependentHistoryComponentHistory (F a.1)).outerDefects := by
      change d ∈ sosSelectedOuterSubfamily (G j).history.lower (fun C => C = Cj)
      exact Finset.mem_filter.mpr ⟨hdj, ⟨hdj, rfl⟩⟩
    let localLabel : SosGroupingInsertionIndex J F := ⟨a, Sum.inl ⟨d, hdLocal⟩⟩
    have hLabelValue : label localLabel = Sum.inl ⟨d, hdL'⟩ := by
      apply congrArg Sum.inl
      apply Subtype.ext
      rfl
    let C0 := (historyOverlapGraph L).connectedComponentMk
      (Sum.inl (⟨d, hdL'⟩ : HistoryOuterDefect L))
    have hComponent : C0 = eLower a := by
      calc
        C0 = (historyOverlapGraph L).connectedComponentMk (label localLabel) := by
          dsimp [C0]
          rw [hLabelValue]
          rfl
        _ = eLower a := by
          change (historyOverlapGraph (sosIndependentInsertedHistory J F hdisj)).connectedComponentMk
            (sosGrouping_insertedLabelEquiv J F hdisj localLabel) =
              sosGrouping_insertedComponent J F hdisj a
          exact sosGrouping_insertedComponent_label J F hdisj a
            (Sum.inl ⟨d, hdLocal⟩)
    obtain ⟨aSelected, hComponentSelected, hownerSelected⟩ :=
      (interfaceBudgetInsertedLowerComponent_selected_iff
        I G hgroups i C0).mp hkeep
    have hComponentSelected' : C0 = eLower aSelected := by
      simpa only [eLower] using hComponentSelected
    have haSelected : a = aSelected :=
      eLower.injective (hComponent.symm.trans hComponentSelected')
    have hji : j = i.1 := by
      have hindexSelected : a.1.1 = i.1 := by
        rw [haSelected]
        exact hownerSelected
      simpa [a, aVal] using hindexSelected
    simpa [hji] using hdj
  · intro hdI
    have hOuterUnion := interfaceProposedLowerInsertedHistory_outer_eq I G hgroups
    have hdL : d ∈ L.outerDefects := by
      rw [hOuterUnion]
      exact Finset.mem_biUnion.mpr ⟨i.1, i.2, hdI⟩
    let C0 := (historyOverlapGraph L).connectedComponentMk
      (Sum.inl (⟨d, hdL⟩ : HistoryOuterDefect L))
    let Cj := (historyOverlapGraph (G i.1).history.lower).connectedComponentMk
      (Sum.inl (⟨d, hdI⟩ : HistoryOuterDefect (G i.1).history.lower))
    have hCj : Cj ∈ interfaceProposedLowerComponentFinset (G i.1) := by
      letI : Fintype (HistoryDefect (G i.1).history.lower) := Fintype.ofFinite _
      unfold Cj interfaceProposedLowerComponentFinset
      exact Finset.mem_image.mpr ⟨Sum.inl ⟨d, hdI⟩, Finset.mem_univ _, rfl⟩
    let aVal : Σ k, (historyOverlapGraph (G k).history.lower).ConnectedComponent :=
      ⟨i.1, Cj⟩
    have haJ : aVal ∈ J := by
      simp [aVal, J, interfaceProposedLowerIndexFinset, i.2, hCj]
    let a : {a // a ∈ J} := ⟨aVal, haJ⟩
    have hdLocal : d ∈ (sosIndependentHistoryComponentHistory (F a.1)).outerDefects := by
      change d ∈ sosSelectedOuterSubfamily (G i.1).history.lower (fun C => C = Cj)
      exact Finset.mem_filter.mpr ⟨hdI, ⟨hdI, rfl⟩⟩
    let localLabel : SosGroupingInsertionIndex J F := ⟨a, Sum.inl ⟨d, hdLocal⟩⟩
    have hLabelValue : label localLabel = Sum.inl ⟨d, hdL⟩ := by
      apply congrArg Sum.inl
      apply Subtype.ext
      rfl
    have hComponent : C0 = eLower a := by
      calc
        C0 = (historyOverlapGraph L).connectedComponentMk (label localLabel) := by
          dsimp [C0]
          rw [hLabelValue]
          rfl
        _ = eLower a := by
          change (historyOverlapGraph (sosIndependentInsertedHistory J F hdisj)).connectedComponentMk
            (sosGrouping_insertedLabelEquiv J F hdisj localLabel) =
              sosGrouping_insertedComponent J F hdisj a
          exact sosGrouping_insertedComponent_label J F hdisj a
            (Sum.inl ⟨d, hdLocal⟩)
    have hkeep : keepLower C0 := by
      apply (interfaceBudgetInsertedLowerComponent_selected_iff I G hgroups i C0).mpr
      exact ⟨a, hComponent, by simp [a, aVal]⟩
    exact Finset.mem_filter.mpr ⟨hdL, ⟨hdL, hkeep⟩⟩

/-- The selected inner states of one inserted base component agree with the source group's
inner states. Each inclusion follows the component selector and identifies the double rebase by
its support and supported values (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetInsertedGroup_selectedInnerFamily_heq
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I}) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
    let C := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
    let keep := interfaceComponents_keepLower H (fun D => D = C)
    let K := sosSelectedTwoStepHistory L keep
    K.intermediate = (G i.1).history.lower.intermediate →
      HEq K.innerDefects (G i.1).history.lower.innerDefects := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let C := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
  let baseKeep := fun D : (interfaceBaseOverlapGraph L V).ConnectedComponent => D = C
  let keep := interfaceComponents_keepLower H baseKeep
  let K := sosSelectedTwoStepHistory L keep
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let houter := sosIndependentOuterFamily_intermediate J F hdisj
  dsimp only at houter
  let hHperiodic := Classical.choose houter
  let hHmsos := (Classical.choose_spec houter).1
  intro hIntermediate
  have hInner : HEq K.innerDefects (G i.1).history.lower.innerDefects := by
      change HEq (sosSelectedRebasedInnerFamily L keep)
        (G i.1).history.lower.innerDefects
      apply sosGrouping_innerFamily_heq_of_stateMatches hIntermediate
      · intro d hd
        change d ∈ Finset.univ.image (sosSelectedInnerRebaseIndex L keep) at hd
        rcases Finset.mem_image.mp hd with ⟨b, -, rfl⟩
        let dL := b.1
        let C₀ := (historyOverlapGraph L).connectedComponentMk (Sum.inr dL)
        have hselect : keep C₀ := by
          change baseKeep ((interfaceBaseOverlapGraph L V).connectedComponentMk (Sum.inl C₀))
          exact b.2
        obtain ⟨aSel, hCsel, howner⟩ :=
          (interfaceBudgetInsertedLowerComponent_selected_iff I G hgroups i C₀).mp hselect
        let eLower := sosGrouping_insertedComponentEquiv J F hdisj
        have hCselected : C₀ = eLower aSel := hCsel
        have hdLmem : dL.val ∈ L.innerDefects := dL.property
        change dL.val ∈ Finset.univ.image
          (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos) at hdLmem
        rcases Finset.mem_image.mp hdLmem with ⟨aIns, -, hIns⟩
        let aIndex : SosIndependentInnerIndex J F := aIns
        let aLower : {a // a ∈ J} := aIndex.1
        let global := sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos aIndex
        have hInsertedDefect : dL =
            sosGrouping_insertedInner J F hdisj aIndex := by
          apply Subtype.ext
          change dL.val = global
          exact hIns.symm
        have hInsertedSupport : dL.val.support = global.support := by
          have hval : dL.val = global := by
            change dL.val = global
            exact hIns.symm
          exact congrArg AxisTorusDefect.support hval
        have hInsertedConfiguration (c : Cube) :
            dL.val.configuration c = global.configuration c := by
          have hval : dL.val = global := by
            change dL.val = global
            exact hIns.symm
          exact congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 1
            (sosIndependentIntermediate J F hdisj) => z.configuration c) hval
        have hComponentLabel : C₀ = eLower aLower := by
          dsimp [C₀]
          rw [hInsertedDefect]
          change (historyOverlapGraph (sosIndependentInsertedHistory J F hdisj)).connectedComponentMk
              (sosGrouping_insertedLabelEquiv J F hdisj
                ⟨aLower, Sum.inr aIndex.2⟩) =
            sosGrouping_insertedComponent J F hdisj aLower
          rw [show sosGrouping_insertedLabelEquiv J F hdisj
              ⟨aLower, Sum.inr aIndex.2⟩ =
              Sum.inr (sosGrouping_insertedInner J F hdisj aIndex) by rfl]
          exact sosGrouping_insertedComponent_label J F hdisj aLower
            (Sum.inr aIndex.2)
        have haEq : aLower = aSel := eLower.injective (hComponentLabel.symm.trans hCselected)
        have hgroup : aLower.1.1 = i.1 := by
          rw [haEq]
          exact howner
        have hsourceIndex : aIndex.1.1.1 = i.1 := by simpa [aLower] using hgroup
        rcases aIndex with ⟨⟨⟨j, Cj⟩, haJ⟩, gLocal⟩
        have hji : j = i.1 := by simpa using hsourceIndex
        subst j
        let hG := (G i.1).history.lower
        let keepG := fun D : (historyOverlapGraph hG).ConnectedComponent => D = Cj
        have hgMem : gLocal.val ∈ sosSelectedRebasedInnerFamily hG keepG := by
          change gLocal.val ∈
            (sosIndependentHistoryComponentHistory
              (interfaceProposedLowerSosComponent (G i.1) Cj)).innerDefects
          exact gLocal.property
        rcases Finset.mem_image.mp hgMem with ⟨bG, -, hbG⟩
        let dG := bG.1.val
        have hdG : dG ∈ (G i.1).history.lower.innerDefects := bG.1.property
        have hSupport : (sosSelectedInnerRebaseIndex L keep b).support = dG.support := by
          calc
            (sosSelectedInnerRebaseIndex L keep b).support = dL.val.support := rfl
            _ = global.support := hInsertedSupport
            _ = gLocal.val.support := rfl
            _ = (sosSelectedInnerRebaseIndex hG keepG bG).support :=
              congrArg AxisTorusDefect.support hbG.symm
            _ = dG.support := rfl
        have hValues : ∀ c : Cube,
            axisPlanePoint 1 c ∈ axisSupportLift 1
              (sosSelectedInnerRebaseIndex L keep b).support →
            (sosSelectedInnerRebaseIndex L keep b).configuration c = dG.configuration c := by
          intro c hc
          have hcL : axisPlanePoint 1 c ∈ axisSupportLift 1 dL.val.support := by
            have hselSupport :
                (sosSelectedInnerRebaseIndex L keep b).support = dL.val.support := rfl
            rw [hselSupport] at hc
            exact hc
          have hcG : axisPlanePoint 1 c ∈ axisSupportLift 1 dG.support := by
            have hc' := hc
            rw [hSupport] at hc'
            exact hc'
          have hSelected := sosSelectedInnerRebaseIndex_eq_on_support L keep b c hcL
          have hLocalSupport : gLocal.val.support = dG.support := by
            calc
              gLocal.val.support = (sosSelectedInnerRebaseIndex hG keepG bG).support :=
                congrArg AxisTorusDefect.support hbG.symm
              _ = dG.support := rfl
          have hInserted : global.configuration c = gLocal.val.configuration c := by
            change rebaseAxisDefectPatch ({gLocal.val} : Finset
              (AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate hG keepG)))
                (sosCarriedSingletonSeparated gLocal.val)
                (sosIndependentIntermediate J F hdisj) c = gLocal.val.configuration c
            exact sosCarried_rebase_eq_defect_on_support (d := gLocal.val) (c := c) (by
              rw [hLocalSupport]
              exact hcG)
          have hLocal := sosSelectedInnerRebaseIndex_eq_on_support hG keepG bG c hcG
          calc
            (sosSelectedInnerRebaseIndex L keep b).configuration c = dL.val.configuration c :=
              hSelected
            _ = global.configuration c := hInsertedConfiguration c
            _ = gLocal.val.configuration c := hInserted
            _ = (sosSelectedInnerRebaseIndex hG keepG bG).configuration c :=
              congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 1
                (sosSelectedIntermediate hG keepG) => z.configuration c) hbG.symm
            _ = dG.configuration c := hLocal
        exact ⟨dG, hdG,
          sosGrouping_innerDefect_heq_of_supported_values hIntermediate
            (sosSelectedInnerRebaseIndex L keep b) dG hSupport hValues⟩
      · intro d hd
        let hG := (G i.1).history.lower
        let Cj := (historyOverlapGraph hG).connectedComponentMk
          (Sum.inr (⟨d, hd⟩ : HistoryInnerDefect hG))
        let keepG := fun D : (historyOverlapGraph hG).ConnectedComponent => D = Cj
        have hSelectedMem : d ∈ sosSelectedInnerSubfamily hG keepG := by
          apply (sosSelectedInnerIndex_val_mem_iff hG keepG d).2
          refine ⟨⟨⟨d, hd⟩, ?_⟩, rfl⟩
          simp [keepG, Cj]
        obtain ⟨bG, hbG⟩ := (sosSelectedInnerIndex_val_mem_iff hG keepG d).1 hSelectedMem
        let eC := sosSelectedInnerRebaseIndex hG keepG bG
        have hCjmem : Cj ∈ interfaceProposedLowerComponentFinset (G i.1) := by
          letI : Fintype (HistoryDefect hG) := Fintype.ofFinite _
          unfold Cj interfaceProposedLowerComponentFinset
          exact Finset.mem_image.mpr ⟨Sum.inr ⟨d, hd⟩, Finset.mem_univ _, rfl⟩
        let aVal : Σ j, (historyOverlapGraph (G j).history.lower).ConnectedComponent :=
          ⟨i.1, Cj⟩
        have haJ : aVal ∈ J := by
          simp [aVal, J, interfaceProposedLowerIndexFinset, i.2, hCjmem]
        have heCmem : eC ∈
            (sosIndependentHistoryComponentHistory
              (interfaceProposedLowerSosComponent (G i.1) Cj)).innerDefects := by
          change eC ∈ sosSelectedRebasedInnerFamily hG keepG
          exact Finset.mem_image.mpr ⟨bG, Finset.mem_univ _, rfl⟩
        let aIns : SosIndependentInnerIndex J F :=
          ⟨⟨aVal, haJ⟩, ⟨eC, heCmem⟩⟩
        let f := sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos aIns
        have hf : f ∈ L.innerDefects := by
          change f ∈ Finset.univ.image
            (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos)
          exact Finset.mem_image.mpr ⟨aIns, Finset.mem_univ _, rfl⟩
        let C₀ := (historyOverlapGraph L).connectedComponentMk (Sum.inr (⟨f, hf⟩))
        let eLower := sosGrouping_insertedComponentEquiv J F hdisj
        let aLower : {a // a ∈ J} := ⟨aVal, haJ⟩
        have hC₀ : C₀ = eLower aLower := by
          change (historyOverlapGraph (sosIndependentInsertedHistory J F hdisj)).connectedComponentMk
            (Sum.inr (sosGrouping_insertedInner J F hdisj ⟨aLower, ⟨eC, heCmem⟩⟩)) =
            sosGrouping_insertedComponent J F hdisj aLower
          exact sosGrouping_insertedComponent_label J F hdisj aLower
            (Sum.inr ⟨eC, heCmem⟩)
        have hownerIndex : (eLower.symm C₀).1.1 = i.1 := by
          calc
            (eLower.symm C₀).1.1 = (eLower.symm (eLower aLower)).1.1 := by rw [hC₀]
            _ = aLower.1.1 := congrArg (fun a : {a // a ∈ J} => a.1.1)
              (eLower.symm_apply_apply aLower)
            _ = i.1 := rfl
        have hbase := interfaceBudgetInsertedLowerBaseComponent_eq_groupComponent
          I G hgroups C₀ i hownerIndex
        have hselect : keep C₀ := by
          change (interfaceBaseOverlapGraph L V).connectedComponentMk (Sum.inl C₀) = C
          exact hbase
        let b : SosSelectedInnerIndex L keep := ⟨⟨f, hf⟩, hselect⟩
        have hb : sosSelectedInnerRebaseIndex L keep b ∈
            sosSelectedRebasedInnerFamily L keep :=
          Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        have hSupport : (sosSelectedInnerRebaseIndex L keep b).support = d.support := by
          calc
            (sosSelectedInnerRebaseIndex L keep b).support = f.support := rfl
            _ = eC.support := rfl
            _ = bG.1.val.support := rfl
            _ = d.support := congrArg AxisTorusDefect.support hbG
        have hValues : ∀ c : Cube,
            axisPlanePoint 1 c ∈ axisSupportLift 1
              (sosSelectedInnerRebaseIndex L keep b).support →
            (sosSelectedInnerRebaseIndex L keep b).configuration c = d.configuration c := by
          intro c hc
          have hcD : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
            rw [← hSupport]
            exact hc
          have hcF : axisPlanePoint 1 c ∈ axisSupportLift 1 f.support := by
            have hselSupport :
                (sosSelectedInnerRebaseIndex L keep b).support = f.support := rfl
            rw [hselSupport] at hc
            exact hc
          have hSelected := sosSelectedInnerRebaseIndex_eq_on_support L keep b c hcF
          have hInserted : f.configuration c = eC.configuration c := by
            change rebaseAxisDefectPatch ({eC} : Finset
              (AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate hG keepG)))
                (sosCarriedSingletonSeparated eC)
                (sosIndependentIntermediate J F hdisj) c = eC.configuration c
            exact sosCarried_rebase_eq_defect_on_support (d := eC) (c := c) (by
              have hcE : axisPlanePoint 1 c ∈ axisSupportLift 1 eC.support := by
                change axisPlanePoint 1 c ∈ axisSupportLift 1 bG.1.val.support
                rw [hbG]
                exact hcD
              exact hcE)
          have hcB : axisPlanePoint 1 c ∈ axisSupportLift 1 bG.1.val.support := by
            rw [hbG]
            exact hcD
          have hLocal := sosSelectedInnerRebaseIndex_eq_on_support hG keepG bG c hcB
          calc
            (sosSelectedInnerRebaseIndex L keep b).configuration c = f.configuration c := hSelected
            _ = eC.configuration c := hInserted
            _ = (sosSelectedInnerRebaseIndex hG keepG bG).configuration c := rfl
            _ = d.configuration c :=
              hLocal.trans (congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 1 hG.intermediate =>
                z.configuration c) hbG)
        exact ⟨sosSelectedInnerRebaseIndex L keep b, hb,
          sosGrouping_innerDefect_heq_of_supported_values hIntermediate
            (sosSelectedInnerRebaseIndex L keep b) d hSupport hValues⟩
  exact hInner

/-- Deleting the inserted base component owned by one input group recovers that group's lower
two-stage history. The inner-family identification follows the SOS selection clause: each state
is traced through the component rebase and the insertion rebase, with support fixed and values
identified on support (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetIsolatedHistory_lower_eq_selected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let keep := interfaceComponents_keepLower X (fun D => D = C)
    (interfaceBudgetIsolatedHistory X C).lower =
      sosSelectedTwoStepHistory X.lower keep := by
  classical
  let keepBase := fun D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent =>
    D = C
  let keep := interfaceComponents_keepLower X keepBase
  let Y := interfaceBudgetIsolatedHistory X C
  let K := sosSelectedTwoStepHistory X.lower keep
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X keepBase)
  have hOuter : Y.lower.outerDefects = K.outerDefects := by
    calc
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keepBase :=
        hdata.1
      _ = sosSelectedOuterSubfamily X.lower keep :=
        interfaceComponents_retainedOuter_eq_sosSelected X keepBase
      _ = K.outerDefects := rfl
  have hIntermediate : Y.lower.intermediate = K.intermediate := by
    calc
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keepBase :=
        hdata.2.1
      _ = sosSelectedIntermediate X.lower keep :=
        interfaceComponents_restrictedIntermediate_eq_sosSelected X keepBase
      _ = K.intermediate := rfl
  have hInner : HEq Y.lower.innerDefects K.innerDefects := by
    change HEq Y.lower.innerDefects (sosSelectedRebasedInnerFamily X.lower keep)
    exact hdata.2.2.1
  have hFinal : Y.lower.finalSurface = K.finalSurface := by
    calc
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keepBase :=
        hdata.2.2.2.1
      _ = K.finalSurface := by
        simpa [K, keep] using
          interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keepBase
  exact interfaceBudgetTwoStepHistory_ext Y.lower K hOuter hIntermediate hInner hFinal

/-- Deleting the inserted base component owned by one input group recovers that group's lower
two-stage history. The inner-family identification follows the SOS selection clause: each state
is traced through the component rebase and the insertion rebase, with support fixed and values
identified on support (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetInsertedGroup_lowerHistory_eq
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I}) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
    (interfaceBudgetIsolatedHistory H
      (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i)).lower =
        (G i.1).history.lower := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let C := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
  let Y := interfaceBudgetIsolatedHistory H C
  let baseKeep := fun D : (interfaceBaseOverlapGraph L V).ConnectedComponent => D = C
  let keep := interfaceComponents_keepLower H baseKeep
  let K := sosSelectedTwoStepHistory L keep
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let houter := sosIndependentOuterFamily_intermediate J F hdisj
  dsimp only at houter
  let hHperiodic := Classical.choose houter
  let hHmsos := (Classical.choose_spec houter).1
  have hOuter : K.outerDefects = (G i.1).history.lower.outerDefects := by
    change sosSelectedOuterSubfamily L keep = _
    exact (interfaceComponents_retainedOuter_eq_sosSelected H (fun D => D = C)).trans
      (interfaceBudgetInsertedGroup_selectedOuter_eq I G hgroups i)
  have hIntermediate : K.intermediate = (G i.1).history.lower.intermediate := by
    calc
      K.intermediate = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          K.outerDefects K.outerSeparated := K.intermediateIsPatch
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          (G i.1).history.lower.outerDefects
          (G i.1).history.lower.outerSeparated :=
        sosGrouping_axisPatch_congr _ _ _ _ hOuter
      _ = (G i.1).history.lower.intermediate :=
        (G i.1).history.lower.intermediateIsPatch.symm
  have hInner : HEq K.innerDefects (G i.1).history.lower.innerDefects :=
    interfaceBudgetInsertedGroup_selectedInnerFamily_heq I G hgroups i hIntermediate
  have hFinal : K.finalSurface = (G i.1).history.lower.finalSurface := by
    have hMapCast := interfaceBudgetFinsetMapCast_heq hIntermediate.symm
      ((G i.1).history.lower.innerDefects)
    have hInnerCast : HEq K.innerDefects
        (((G i.1).history.lower.innerDefects).map
          (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hIntermediate.symm)).toEmbedding) :=
      hInner.trans hMapCast
    have hInnerEq : K.innerDefects =
        (((G i.1).history.lower.innerDefects).map
          (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hIntermediate.symm)).toEmbedding) :=
      eq_of_heq hInnerCast
    have hCastSep : AxisDefectFamilySeparated
        (((G i.1).history.lower.innerDefects).map
          (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hIntermediate.symm)).toEmbedding) := by
      rw [← hInnerEq]
      exact K.innerSeparated
    calc
      K.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1
          K.intermediate K.innerDefects K.innerSeparated := K.finalIsPatch
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 1
          K.intermediate
          (((G i.1).history.lower.innerDefects).map
            (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hIntermediate.symm)).toEmbedding)
          hCastSep := sosGrouping_axisPatch_congr _ _ K.innerSeparated hCastSep hInnerEq
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 1
          (G i.1).history.lower.intermediate
          (G i.1).history.lower.innerDefects
          (G i.1).history.lower.innerSeparated :=
        interfaceBudgetAxisOnePatch_cast hIntermediate.symm
          (G i.1).history.lower.innerDefects
          (G i.1).history.lower.innerSeparated hCastSep
      _ = (G i.1).history.lower.finalSurface :=
        (G i.1).history.lower.finalIsPatch.symm
  have hK : K = (G i.1).history.lower :=
    interfaceBudgetTwoStepHistory_ext K (G i.1).history.lower
      hOuter hIntermediate hInner hFinal
  have hY : Y.lower = K := interfaceBudgetIsolatedHistory_lower_eq_selected H C
  exact hY.trans hK

/-!
## Inserted group lower history identity

```lean
theorem interfaceBudgetInsertedGroup_lowerHistory_eq
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I}) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let H := interfaceProposedCompleteHistory_of_localAgreement I G L hLocal
    (interfaceBudgetIsolatedHistory H
      (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i)).lower =
        (G i.1).history.lower
```

* `I`, `G`, and `hgroups` are the finite family of inserted component histories and their
  pairwise disjoint assigned footprints.
* The selected output component is `interfaceBudgetInsertedBaseComponentsEquiv ... i`.
* The deleted lower history's outer family is the component's selected outer subfamily.
* Its intermediate surface agrees with the input component patch identity.
* Its selected inner family is identified by defect support equality, equality of values on
  supported cubes, and the two insertion rebases; the final surface then follows by patch identity.
* The conclusion identifies the complete two-stage lower history by `twoStepHistory` extensionality.

-/

end
end TiltedIsing.Impl.Interface

end
