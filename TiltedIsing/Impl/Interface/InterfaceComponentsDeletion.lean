-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsBubbleFree
public import TiltedIsing.Impl.Interface.IsolatedPatchEnergy
public import TiltedIsing.Impl.Interface.FirstFiberQuotientGas
public import TiltedIsing.Impl.Sos.ActualLayerQuotientBridge
public import TiltedIsing.Impl.Sos.CarriedSelection

/-! # Independent deletion of interface history components

This module assembles the retained third-stage family over the recomputed lower reference. The
family is formed by the individual first-exit rebasing, its separation is inherited from the old
compatible family, and its simultaneous admissibility follows from quotient one-step insertion
(the proof of Lemma 3.24 [`lem:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Rebase one selected vertical defect over the lower output recomputed after deleting whole
base groups (the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceComponents_rebasedRetainedVerticalDefect
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥(interfaceRetainedVerticalDefects X keep)) :
    AxisTorusDefect n Θ₁ Θ₂ 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep) := by
  classical
  have hd := Finset.mem_filter.mp d.property
  let hmember := Classical.choose hd.2
  have hkeep := Classical.choose_spec hd.2
  let h' : twoStepHistory n Θ₁ Θ₂ φ hφ :=
    Classical.choose (interfaceComponents_lowerDeletion X keep)
  have h'fields := Classical.choose_spec (interfaceComponents_lowerDeletion X keep)
  have hfinal : h'.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    h'fields.2.2.2.1
  let ref : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨interfaceRestrictedOutput X.lower X.verticalDefects keep, by
      simpa [hfinal] using h'.finalPeriodic⟩
  have holdSpin : sosSpin (interfaceLowerHistoryReference X.lower).val = X.lower.finalSurface :=
    interfaceLowerHistoryReference_spin X.lower
  have hnewSpin : sosSpin (interfaceLowerHistoryReference h').val = ref.val := by
    calc
      _ = h'.finalSurface := interfaceLowerHistoryReference_spin h'
      _ = ref.val := hfinal
  have hlocal (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support) :
      X.lower.finalSurface c = ref.val c := by
    have hnb : axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.1.support) :=
      mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint 2 c) (x := axisPlanePoint 2 c)
        hc (by simp [sqStarDist_eq_supDist])
    exact (interfaceRestrictedLower_neighborhood_eq X.lower X.verticalDefects keep
      ⟨d.1, hd.1⟩ hkeep (c.1, c.2.1) hnb c.2.2).2.symm
  have hlocalGraph (c : Cube) (hc : axisPlanePoint 2 c ∈
      nbhd2 (axisSupportLift 2 d.1.support)) :
      sosSpin (interfaceLowerHistoryReference X.lower).val c =
        sosSpin (interfaceLowerHistoryReference h').val c := by
    have heq := interfaceRestrictedLower_neighborhood_eq X.lower X.verticalDefects keep
      ⟨d.1, hd.1⟩ hkeep (c.1, c.2.1) hc c.2.2
    calc
      _ = X.lower.finalSurface c := congrFun holdSpin c
      _ = ref.val c := heq.2.symm
      _ = sosSpin (interfaceLowerHistoryReference h').val c :=
        (congrFun hnewSpin c).symm
  have hNewConfig : ∃ M : ℕ,
      sosSpin (interfaceLowerHistoryReference h').val ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    exact ⟨ref.property.choose, by simpa [hnewSpin] using ref.property.choose_spec⟩
  have hTransportLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.1.support) →
        X.lower.finalSurface c = sosSpin (interfaceLowerHistoryReference h').val c := by
    intro c hc
    calc
      X.lower.finalSurface c = sosSpin (interfaceLowerHistoryReference X.lower).val c :=
        (congrFun holdSpin c).symm
      _ = sosSpin (interfaceLowerHistoryReference h').val c := hlocalGraph c hc
  have hadmHeight := @interfaceRebaseVerticalDefect_admissible n Θ₁ Θ₂
    (interfaceLowerHistoryReference h').val X.lower.finalSurface d.1 hNewConfig
    hTransportLocal
  have hmono : AntitoneIn 2 ref.val := by
    change AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
    rw [← hfinal]
    exact h'.finalSos
  have hfix : tetris 2 ref.val = ref.val :=
    tetris_eq_self_of_antitone 2 ref.val
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ ref.property.choose ref.val
        ref.property.choose_spec 2) hmono
  have hloc : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.1.support →
        X.lower.finalSurface c = ref.val c := by
    intro c hc
    apply hlocal
    change axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support
    exact hc
  have hadm : ∃ M : ℕ,
      rebaseAxisDefectPatch ({d.1} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated d.1) ref.val ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
        (rebaseAxisDefectPatch ({d.1} : Finset
          (AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface))
          (sosPositiveLocality_singletonSeparated d.1) ref.val) := by
    simpa [hnewSpin] using hadmHeight
  exact sosPositiveLocality_rebaseDefect d.1 ref hfix hloc hadm

/-- Rebased retained defects keep their quotient supports. -/
theorem interfaceComponents_rebasedRetainedVerticalDefect_support
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥(interfaceRetainedVerticalDefects X keep)) :
    (interfaceComponents_rebasedRetainedVerticalDefect X keep d).support = d.1.support := by
  rfl

/-- The combined rebase of one retained defect agrees with its original configuration on the
whole old support. -/
theorem interfaceComponents_rebasedRetainedVerticalDefect_eq_on_support
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥(interfaceRetainedVerticalDefects X keep)) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support) :
    (interfaceComponents_rebasedRetainedVerticalDefect X keep d).configuration c =
      d.1.configuration c := by
  change rebaseAxisDefectPatch ({d.1} : Finset
      (AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface))
      (sosPositiveLocality_singletonSeparated d.1)
      (interfaceRestrictedOutput X.lower X.verticalDefects keep) c = d.1.configuration c
  exact rebaseAxisDefectPatch_eq_on_support _ _ _ d.1 (by simp) c hc

/-- All retained third-stage states, rebased over the recomputed output reference. -/
noncomputable def interfaceComponents_rebasedRetainedVerticalFamily
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)) :=
  (interfaceRetainedVerticalDefects X keep).attach.image
    (interfaceComponents_rebasedRetainedVerticalDefect X keep)

/-- Deleting groups preserves the nonempty supports of all retained vertical defects. -/
theorem interfaceComponents_rebasedRetainedVerticalFamily_nonempty
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∀ d ∈ interfaceComponents_rebasedRetainedVerticalFamily X keep, d.support.Nonempty := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
  have he' := Finset.mem_filter.mp e.property
  exact (interfaceComponents_rebasedRetainedVerticalDefect_support X keep e).symm ▸
    X.verticalNonempty e.1 he'.1

/-- Compatibility is inherited by the rebased retained family because each rebase preserves its
support (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_rebasedRetainedVerticalFamily_separated
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    AxisDefectFamilySeparated (interfaceComponents_rebasedRetainedVerticalFamily X keep) := by
  intro d hd e he hne q hq r hr hqr
  rcases Finset.mem_image.mp hd with ⟨d₀, hd₀, rfl⟩
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  have hne₀ : d₀.1 ≠ e₀.1 := by
    intro heq
    apply hne
    exact congrArg (interfaceComponents_rebasedRetainedVerticalDefect X keep)
      (Subtype.ext heq)
  have hq₀ : q ∈ d₀.1.support := by
    rw [← interfaceComponents_rebasedRetainedVerticalDefect_support X keep d₀]
    exact hq
  have hr₀ : r ∈ e₀.1.support := by
    rw [← interfaceComponents_rebasedRetainedVerticalDefect_support X keep e₀]
    exact hr
  exact interfaceRetainedVerticalDefects_separated X keep d₀.1 d₀.property e₀.1
    e₀.property hne₀ q hq₀ r hr₀ hqr

/-- The simultaneous retained patch is the third-stage state obtained by whole-group deletion.
This is the family-level comparison needed before applying the quotient insertion theorem. -/
theorem interfaceComponents_rebasedRetainedVerticalFamily_patch_eq
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    combineAxisDefectFamily n Θ₁ Θ₂ 2
        (interfaceRestrictedOutput X.lower X.verticalDefects keep)
        (interfaceComponents_rebasedRetainedVerticalFamily X keep)
        (interfaceComponents_rebasedRetainedVerticalFamily_separated X keep) =
      interfaceRestrictedInterface X keep := by
  classical
  funext c
  let F := interfaceRetainedVerticalDefects X keep
  let G := interfaceComponents_rebasedRetainedVerticalFamily X keep
  let hG := interfaceComponents_rebasedRetainedVerticalFamily_separated X keep
  by_cases hGmem : ∃ d ∈ G, axisPlanePoint 2 c ∈ axisSupportLift 2 d.support
  · obtain ⟨d, hd, hc⟩ := hGmem
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    have hsource : axisPlanePoint 2 c ∈ axisSupportLift 2 e.1.support := by
      rw [← interfaceComponents_rebasedRetainedVerticalDefect_support X keep e]
      exact hc
    have hnew : combineAxisDefectFamily n Θ₁ Θ₂ 2
        (interfaceRestrictedOutput X.lower X.verticalDefects keep) G hG c =
        (interfaceComponents_rebasedRetainedVerticalDefect X keep e).configuration c :=
      combineAxisDefectFamily_eq_on_support G hG _
        (Finset.mem_image.mpr ⟨e, he, rfl⟩) c hc
    have hold : interfaceRestrictedInterface X keep c = e.1.configuration c := by
      unfold interfaceRestrictedInterface
      exact rebaseAxisDefectPatch_eq_on_support F
        (interfaceRetainedVerticalDefects_separated X keep)
        (interfaceRestrictedOutput X.lower X.verticalDefects keep)
        e.1 (by simpa using he) c hsource
    rw [hnew, interfaceComponents_rebasedRetainedVerticalDefect_eq_on_support X keep e c hsource,
      hold]
  · have hsource : ∀ d ∈ F, axisPlanePoint 2 c ∉ axisSupportLift 2 d.support := by
      intro d hd hc
      apply hGmem
      refine ⟨interfaceComponents_rebasedRetainedVerticalDefect X keep ⟨d, hd⟩,
        Finset.mem_image.mpr ⟨⟨d, hd⟩, by simp, rfl⟩, ?_⟩
      rw [interfaceComponents_rebasedRetainedVerticalDefect_support X keep ⟨d, hd⟩]
      exact hc
    have hnew := combineAxisDefectFamily_eq_off_support G hG c (by
      intro d hd hc
      exact hGmem ⟨d, hd, hc⟩)
    have hold : interfaceRestrictedInterface X keep c =
        interfaceRestrictedOutput X.lower X.verticalDefects keep c := by
      unfold interfaceRestrictedInterface rebaseAxisDefectPatch
      apply dif_neg
      rintro ⟨d, hd, hc⟩
      exact hsource d hd hc
    rw [hnew, hold]

/-- A same-spin path transfers to the plane no-bubble path relation. -/
private theorem interfaceDeletion_occupiedPath_to_bubblePath {σ : Cube → Bool} {a b : Cube}
    (ha : σ a = true) (p : OccupiedPath σ a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ σ y = σ a) a b := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans ha.symm⟩

private theorem interfaceDeletion_vacantPath_to_bubblePath {σ : Cube → Bool} {a b : Cube}
    (ha : σ a = false) (p : VacantPath σ a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ σ y = σ a) a b := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans ha.symm⟩

/-- A plane no-bubble proof and a finite tilted carrier give the corresponding source torus
no-bubble condition (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfacePlaneNoBubble_to_isBubbleFree
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {σ : Cube → Bool}
    (hcfg : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hnb : PlaneNoBubble σ) : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ := by
  intro c
  by_cases hc : σ c = true
  · obtain ⟨d, hp, ht⟩ := hnb.2.1 c hc
    obtain ⟨e, he, hs⟩ := occupiedTailPath_to_bottomSlab hp ht n Θ₁ Θ₂ M
    exact ⟨e, interfaceDeletion_occupiedPath_to_bubblePath hc he, by simpa [hc] using hs⟩
  · have hc' : σ c = false := Bool.eq_false_of_not_eq_true hc
    obtain ⟨d, hp, ht⟩ := hnb.2.2 c hc'
    obtain ⟨e, he, hs⟩ := vacantTailPath_to_topSlab hp ht n Θ₁ Θ₂ M
    exact ⟨e, interfaceDeletion_vacantPath_to_bubblePath hc' he, by simpa [hc'] using hs⟩

/-- The retained third-stage family is simultaneously admissible over the recomputed lower
reference (the proof of Lemma 3.24 [`lem:interface-components`]). The quotient one-step gas inserts the separated
rebased defects together, and its no-bubble clause transfers to the finite cylinder by the
vertical tail argument. -/
theorem interfaceComponents_rebasedRetainedInterface_admissible
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ M : ℕ,
      interfaceRestrictedInterface X keep ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (interfaceRestrictedInterface X keep) := by
  classical
  let output := interfaceRestrictedOutput X.lower X.verticalDefects keep
  let F := interfaceComponents_rebasedRetainedVerticalFamily X keep
  let hF := interfaceComponents_rebasedRetainedVerticalFamily_separated X keep
  let h' : twoStepHistory n Θ₁ Θ₂ φ hφ :=
    Classical.choose (interfaceComponents_lowerDeletion X keep)
  have h'fields := Classical.choose_spec (interfaceComponents_lowerDeletion X keep)
  have hfinal : h'.finalSurface = output := h'fields.2.2.2.1
  have hcarrier : output ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ h'.finalPeriodic.choose := by
    rw [← hfinal]
    exact h'.finalPeriodic.choose_spec
  have hmono : AntitoneIn 2 output := by
    change AntitoneIn 2 output
    rw [← hfinal]
    exact h'.finalSos
  let ref : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨output, ⟨h'.finalPeriodic.choose, hcarrier⟩⟩
  have hfix : tetris 2 output = output :=
    axisConfigTetris_eq_self_of_antitone 2 h'.finalPeriodic.choose output hcarrier hmono
  let h := axisConfigQuotientPeriodicHeight 2 h'.finalPeriodic.choose output hcarrier
  have href : axisRotatedConfig 2 output = sosSpin h.1 := by
    simpa [h, axisConfigQuotientPeriodicHeight] using
      axisRotatedConfig_eq_sosSpin_axisConfigHeight 2 h'.finalPeriodic.choose
        output hcarrier hmono
  let e : Fin F.card ≃ {d // d ∈ F} :=
    (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin {d // d ∈ F}).symm
  have hheight : ∀ d ∈ F, axisQuotientHeight d = h.1 := by
    intro d hd
    rw [axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage
      d h'.finalPeriodic.choose hcarrier hfix]
    rfl
  have hpre := axisDefectFamily_quotientPreimagesOnReference F
    (interfaceComponents_rebasedRetainedVerticalFamily_nonempty X keep) hF e h hheight href
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let I : Fin F.card → Cube → Bool :=
    fun j => axisRotatedConfig 2 (e j).1.configuration
  have hpatchAdmissible : AdmissibleOneStep (combineQuotientPatches Q h D I) :=
    (interfaceVerticalGas Q h).1 F.card D I hpre.2.2.1
      (fun j => hpre.2.2.2.1 j) |>.2.1
  have hrotatedAdmissible : AdmissibleOneStep
      (axisRotatedConfig 2
        (combineAxisDefectFamily n Θ₁ Θ₂ 2 output F hF)) := by
    rw [hpre.2.2.2.2.2]
    exact hpatchAdmissible
  have hcombinedAdmissible : AdmissibleOneStep
      (combineAxisDefectFamily n Θ₁ Θ₂ 2 output F hF) := by
    have hrotate (σ : Cube → Bool) : axisRotatedConfig 2 σ = σ := by
      funext c
      rfl
    simpa only [hrotate] using hrotatedAdmissible
  have hpatch := interfaceComponents_rebasedRetainedVerticalFamily_patch_eq X keep
  have hinterfaceAdmissible : AdmissibleOneStep (interfaceRestrictedInterface X keep) := by
    rw [← hpatch]
    exact hcombinedAdmissible
  have hnoBubble : PlaneNoBubble (interfaceRestrictedInterface X keep) :=
    (admissibleOneStep_iff_planeNoBubble _).mp hinterfaceAdmissible |>.1
  have hreference : ∃ M : ℕ,
      interfaceRestrictedInterface X keep ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    change ∃ M : ℕ,
      rebaseAxisDefectPatch (interfaceRetainedVerticalDefects X keep)
        (interfaceRetainedVerticalDefects_separated X keep) output ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
    exact rebaseAxisDefectPatch_periodic (interfaceRetainedVerticalDefects X keep)
      (interfaceRetainedVerticalDefects_separated X keep) ref
  obtain ⟨M, hcfg⟩ := hreference
  exact ⟨M, hcfg, interfacePlaneNoBubble_to_isBubbleFree hcfg hnoBubble⟩

/-- Delete a selected set of whole history components. The lower history, third-stage defect
family, and final interface are the recomputed retained patches; their exact energy is the sum of
the retained stage excesses (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_independentDeletion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      HEq Y.verticalDefects (interfaceComponents_rebasedRetainedVerticalFamily X keep) ∧
      Y.interface = interfaceRestrictedInterface X keep ∧
      twoStepHistory.excess Y.lower =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate) ∧
      Y.excess =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate)) +
        ∑ d ∈ interfaceRetainedVerticalDefects X keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.finalSurface) := by
  classical
  let h' : twoStepHistory n Θ₁ Θ₂ φ hφ :=
    Classical.choose (interfaceComponents_lowerDeletion X keep)
  have h'fields := Classical.choose_spec (interfaceComponents_lowerDeletion X keep)
  have hfinal : h'.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    h'fields.2.2.2.1
  let lower' : twoStepHistory n Θ₁ Θ₂ φ hφ := {
    outerDefects := h'.outerDefects
    outerSupportsNonempty := h'.outerSupportsNonempty
    outerSeparated := h'.outerSeparated
    intermediate := h'.intermediate
    intermediatePeriodic := h'.intermediatePeriodic
    intermediateHmsos := h'.intermediateHmsos
    intermediateIsPatch := h'.intermediateIsPatch
    outerTetris := h'.outerTetris
    innerDefects := h'.innerDefects
    innerSupportsNonempty := h'.innerSupportsNonempty
    innerSeparated := h'.innerSeparated
    finalSurface := interfaceRestrictedOutput X.lower X.verticalDefects keep
    finalPeriodic := by
      obtain ⟨M, hM⟩ := h'.finalPeriodic
      exact ⟨M, by rw [← hfinal]; exact hM⟩
    finalSos := by
      change AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
      rw [← hfinal]
      exact h'.finalSos
    finalIsPatch := by
      rw [← hfinal]
      exact h'.finalIsPatch
    innerTetris := by
      rw [← hfinal]
      exact h'.innerTetris
  }
  let F := interfaceComponents_rebasedRetainedVerticalFamily X keep
  let hF := interfaceComponents_rebasedRetainedVerticalFamily_separated X keep
  have hreferenceCarrier : interfaceRestrictedOutput X.lower X.verticalDefects keep ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ h'.finalPeriodic.choose := by
    rw [← hfinal]
    exact h'.finalPeriodic.choose_spec
  have hreferenceMono : AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep) := by
    change AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
    rw [← hfinal]
    exact h'.finalSos
  have hfixOutput : tetris 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep) =
      interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    axisConfigTetris_eq_self_of_antitone 2 h'.finalPeriodic.choose
      (interfaceRestrictedOutput X.lower X.verticalDefects keep) hreferenceCarrier hreferenceMono
  have hTetris := combineAxisDefectFamily_tetrisImage 2
    ⟨interfaceRestrictedOutput X.lower X.verticalDefects keep,
      ⟨h'.finalPeriodic.choose, hreferenceCarrier⟩⟩ F hF hfixOutput
    (fun d hd => d.tetrisImage)
  have hpatch := interfaceComponents_rebasedRetainedVerticalFamily_patch_eq X keep
  obtain ⟨M, hcfg, hbubble⟩ := interfaceComponents_rebasedRetainedInterface_admissible X keep
  have houter := h'fields.1
  have hintermediate := h'fields.2.1
  have hLowerExcess := h'fields.2.2.2.2.2
  let Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ := {
    lower := lower'
    verticalDefects := F
    verticalNonempty := interfaceComponents_rebasedRetainedVerticalFamily_nonempty X keep
    verticalSeparated := hF
    interface := interfaceRestrictedInterface X keep
    interfaceAdmissible := ⟨M, hcfg, hbubble⟩
    interfaceIsPatch := hpatch.symm
    verticalTetris := by
      rw [← hpatch]
      exact hTetris
  }
  refine ⟨Y, ?_, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · simpa [Y, lower', h'] using houter
  · simpa [Y, lower', h'] using hintermediate
  · rfl
  · calc
      lower'.excess = h'.excess := by
        simp [twoStepHistory.excess, lower', hfinal]
      _ = _ := hLowerExcess
  · simpa [Y, CompleteInterfaceHistory.excess] using
      interfaceComponents_restrictedEnergy_eq_retainedStageSums X keep

/-- A proposed group for the insertion argument is supplied by its own complete history over the
common reference (the proof of Lemma 3.24 [`lem:interface-components`]). Each member of a finite family therefore
has its own lower stages and third-stage states. -/
structure InterfaceProposedGroupHistory {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} where
  history : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ
  component :
    (interfaceBaseOverlapGraph history.lower history.verticalDefects).ConnectedComponent
  everyMemberBelongs : ∀ d : InterfaceBaseObject history.lower history.verticalDefects,
    d ∈ component.supp

/-- The union of actual assigned lower and third-stage footprints of a proposed group, all on the
common final reference (the proof of Lemma 3.24 [`lem:interface-components`]). -/
def interfaceProposedGroupFootprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    Set OrientedReferenceFace :=
  (interfaceBaseFootprintComponents G.history.lower G.history.verticalDefects G.component).1

/-- Every lower history component footprint is included in the proposed group's assigned union. -/
theorem interfaceProposedGroup_lowerFootprint_subset
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    historyFootprint G.history.lower C ⊆ interfaceProposedGroupFootprint G := by
  intro q hq
  exact Set.mem_iUnion₂.mpr ⟨Sum.inl C, G.everyMemberBelongs (Sum.inl C), hq⟩

/-- Every vertical defect's assigned footprint is included in the proposed group's assigned
union. -/
theorem interfaceProposedGroup_verticalFootprint_subset
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (d : ↥G.history.verticalDefects) :
    interfaceBaseAssignedFootprint G.history.lower G.history.verticalDefects (Sum.inr d) ⊆
      interfaceProposedGroupFootprint G := by
  intro q hq
  exact Set.mem_iUnion₂.mpr ⟨Sum.inr d, G.everyMemberBelongs (Sum.inr d), hq⟩

/-- Disjoint proposed-group footprints imply disjointness of every pair of assigned member
footprints, including members from different lower histories (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedGroups_assignedFootprints_disjoint
    (G H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hGH : Disjoint (interfaceProposedGroupFootprint G)
      (interfaceProposedGroupFootprint H))
    (a : InterfaceBaseObject G.history.lower G.history.verticalDefects)
    (b : InterfaceBaseObject H.history.lower H.history.verticalDefects) :
    Disjoint
      (interfaceBaseAssignedFootprint G.history.lower G.history.verticalDefects a)
      (interfaceBaseAssignedFootprint H.history.lower H.history.verticalDefects b) := by
  apply Set.disjoint_left.mpr
  intro q hqa hqb
  exact (Set.disjoint_left.mp hGH)
    (Set.mem_iUnion₂.mpr ⟨a, G.everyMemberBelongs a, hqa⟩)
    (Set.mem_iUnion₂.mpr ⟨b, H.everyMemberBelongs b, hqb⟩)

/-- The lower SOS components occurring in one proposed history, enumerated without duplicating a
component when several of its defects lie in it. -/
noncomputable def interfaceProposedLowerComponentFinset
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    Finset ((historyOverlapGraph G.history.lower).ConnectedComponent) := by
  classical
  letI : Fintype (HistoryDefect G.history.lower) := Fintype.ofFinite _
  exact Finset.univ.image fun d : HistoryDefect G.history.lower =>
    (historyOverlapGraph G.history.lower).connectedComponentMk d

/-- A connected lower history component, packaged for `sosCarriedInsertion`. -/
def interfaceProposedLowerSosComponent
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ :=
  ⟨G.history.lower, C⟩

/-- Finite dependent index set of all lower SOS components in a finite collection of proposed
groups. -/
noncomputable def interfaceProposedLowerIndexFinset {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    Finset (Σ i, (historyOverlapGraph (G i).history.lower).ConnectedComponent) :=
  I.sigma fun i => interfaceProposedLowerComponentFinset (G i)

/-- Disjoint whole-group footprints force the lower footprints of distinct proposed histories to
be disjoint. -/
theorem interfaceProposedLowerFootprints_disjoint_of_group_disjoint
    (G H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hGH : Disjoint (interfaceProposedGroupFootprint G)
      (interfaceProposedGroupFootprint H))
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent)
    (D : (historyOverlapGraph H.history.lower).ConnectedComponent) :
    Disjoint (historyFootprint G.history.lower C) (historyFootprint H.history.lower D) := by
  apply Set.disjoint_left.mpr
  intro q hq hr
  exact (Set.disjoint_left.mp hGH)
    (interfaceProposedGroup_lowerFootprint_subset G C hq)
    (interfaceProposedGroup_lowerFootprint_subset H D hr)

/-- The flattened lower-component family has pairwise disjoint carried footprints whenever the
proposed group footprints are pairwise disjoint. Within a group this is the connected-component
disjointness of the lower overlap graph. -/
theorem interfaceProposedLowerSosComponents_pairwiseDisjoint {ι : Type*}
    (I : Finset ι) (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∀ a ∈ interfaceProposedLowerIndexFinset I G,
      ∀ b ∈ interfaceProposedLowerIndexFinset I G, a ≠ b →
        Disjoint
          (sosIndependentHistoryComponentFootprint
            (interfaceProposedLowerSosComponent (G a.1) a.2))
          (sosIndependentHistoryComponentFootprint
            (interfaceProposedLowerSosComponent (G b.1) b.2)) := by
  classical
  intro a ha b hb hab
  rcases Finset.mem_sigma.mp ha with ⟨haI, haC⟩
  rcases Finset.mem_sigma.mp hb with ⟨hbI, hbC⟩
  cases a with
  | mk i C =>
    cases b with
    | mk j D =>
      change Disjoint (historyFootprint (G i).history.lower C)
        (historyFootprint (G j).history.lower D)
      by_cases hij : i = j
      · subst j
        have hCD : C ≠ D := by
          intro hCD
          apply hab
          cases hCD
          rfl
        exact historyFootprint_disjoint (G i).history.lower C D hCD
      · exact interfaceProposedLowerFootprints_disjoint_of_group_disjoint
          (G i) (G j) (hgroups i haI j hbI hij) C D

/-- Combine the lower histories supplied by a finite family of separate proposed groups. The
components are flattened across histories, then `sosCarriedInsertion` constructs the joint two-step
history and proves its exact excess sum (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceProposedLowerHistories_insert
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      twoStepHistory.excess h =
        ∑ a ∈ interfaceProposedLowerIndexFinset I G,
          (sosIndependentHistoryComponentHistory
            (interfaceProposedLowerSosComponent (G a.1) a.2)).excess := by
  classical
  let J := interfaceProposedLowerIndexFinset I G
  let X : (Σ i, (historyOverlapGraph (G i).history.lower).ConnectedComponent) →
      SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ := fun a =>
    interfaceProposedLowerSosComponent (G a.1) a.2
  have hdisj : ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
      Disjoint (sosIndependentHistoryComponentFootprint (X a))
        (sosIndependentHistoryComponentFootprint (X b)) := by
    intro a ha b hb hab
    exact interfaceProposedLowerSosComponents_pairwiseDisjoint I G hgroups a ha b hb hab
  obtain ⟨h, -, -, -, -, -, hex⟩ := sosCarriedInsertion J X hdisj
  exact ⟨h, by simpa [J, X] using hex⟩

/-- This is the single-history restriction consequence of deletion. It is deliberately not named
as the source's independent-insertion result: the source insertion combines histories supplied
separately for each proposed group (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_insertSelectedSubhistory
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      HEq Y.verticalDefects (interfaceComponents_rebasedRetainedVerticalFamily X keep) ∧
      Y.interface = interfaceRestrictedInterface X keep ∧
      Y.excess =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate)) +
        ∑ d ∈ interfaceRetainedVerticalDefects X keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.finalSurface) := by
  obtain ⟨Y, houter, hintermediate, hfinal, hvertical, hinterface, _, hexcess⟩ :=
    interfaceComponents_independentDeletion X keep
  exact ⟨Y, houter, hintermediate, hfinal, hvertical, hinterface, hexcess⟩

end TiltedIsing.Impl.Interface

end

/-!
## Statements

### `lem:interface-components#independent-deletion`

```lean
theorem interfaceComponents_independentDeletion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      HEq Y.verticalDefects (interfaceComponents_rebasedRetainedVerticalFamily X keep) ∧
      Y.interface = interfaceRestrictedInterface X keep ∧
      twoStepHistory.excess Y.lower =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate) ∧
      Y.excess =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate)) +
        ∑ d ∈ interfaceRetainedVerticalDefects X keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.finalSurface)
```

* `X` is the complete three-stage history; `keep` selects whole connected components of its
  base-overlap graph.
* `Y.lower` records the retained outer, intermediate, and final lower stages. `Y.verticalDefects`
  is heterogeneous-equal to the family of retained states rebased over the recomputed lower
  reference; each member preserves its quotient support and agrees with the original state on
  that support by `interfaceComponents_rebasedRetainedVerticalDefect_support` and
  `interfaceComponents_rebasedRetainedVerticalDefect_eq_on_support`.
* `Y.interface` is the simultaneous retained patch. Since `Y` is a `CompleteInterfaceHistory`,
  its lower history, third-stage family, and final interface satisfy their admissibility fields.
* The last two clauses give exact lower-stage and full-history excess additivity, preserving the
  source's retained energy terms.
* the proof of Lemma 3.24 [`lem:interface-components`]: lower-stage deletion uses `lem:sos-carried-components`; the third-stage
  family is rebased using the first-exit neighborhood argument in the proof of Lemma 3.24 [`lem:interface-components`] and inserted over
  the joint reference by the quotient gas in the proof of Lemma 3.24 [`lem:interface-components`].

### Separate proposed-group carrier (insertion preparation)

```lean
structure InterfaceProposedGroupHistory where
  history : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ
  component : (interfaceBaseOverlapGraph history.lower history.verticalDefects).ConnectedComponent
  everyMemberBelongs : ∀ d : InterfaceBaseObject history.lower history.verticalDefects,
    d ∈ component.supp
```

* Each `history` is separate input data over the shared reference `φ`; `component` selects its
  connected base group, and `everyMemberBelongs` records that the input is the isolated history of
  that one group.
* `interfaceProposedGroupFootprint` is the selected group's union of actual lower and third-stage
  assigned footprints.
* `interfaceProposedGroup_lowerFootprint_subset` and
  `interfaceProposedGroup_verticalFootprint_subset` expose the inclusions needed to transfer
  separation from distinct proposed groups to their actual defect supports.
* `interfaceProposedGroups_assignedFootprints_disjoint` shows that disjoint whole-group
  footprints imply disjointness for every pair of assigned member footprints.
* The lower-stage insertion helper is:

```lean
theorem interfaceProposedLowerHistories_insert
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      twoStepHistory.excess h =
        ∑ a ∈ interfaceProposedLowerIndexFinset I G,
          (sosIndependentHistoryComponentHistory
            (interfaceProposedLowerSosComponent (G a.1) a.2)).excess
```

  `I` indexes separately supplied group histories, `G i` is the actual lower and vertical data
  for group `i`, and `hgroups` is exactly their pairwise disjointness on the source-assigned
  footprints. The finite index flattens every lower SOS connected component across the different
  histories; the conclusion is the combined admissible lower history and its exact excess sum.
* the proof of Lemma 3.24 [`lem:interface-components`] still requires a theorem combining a finite family of these independently
  supplied group histories. That cross-history insertion theorem is not claimed by this module.
 -/
