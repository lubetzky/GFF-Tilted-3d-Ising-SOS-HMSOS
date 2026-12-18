-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecovery
public import TiltedIsing.Impl.Interface.HistoryPatch

/-! # The physical complete histories are the lattice-parametrized ones at `P = physicalPeriods`

Weight-preserving bijections between `AxisTorusDefect`, `twoStepHistory`,
`CompleteInterfaceHistory` and `CylAxisDefect`, `CylTwoStepHistory`, `CylCompleteHistory` at
`P = physicalPeriods n Θ₁ Θ₂`, preserving every surface, defect configuration, defect support, and
the excess (§3.3.3 [`sec:interface-components`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- A physical defect is a defect of the physical cylinder. -/
def axisDefectToCyl {i : Fin 3} {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ where
  configuration := d.configuration
  support := d.support
  periodicBubbleFree :=
    (cylInterface_physical_iff n Θ₁ Θ₂ _).mpr d.periodicBubbleFree
  tetrisImage := d.tetrisImage
  supportLiftEq := d.supportLiftEq
  connected := d.connected

/-- A defect of the physical cylinder is a physical defect. -/
def cylToAxisDefect {i : Fin 3} {φ : Cube → Bool}
    (d : CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ) : AxisTorusDefect n Θ₁ Θ₂ i φ where
  configuration := d.configuration
  support := d.support
  periodicBubbleFree :=
    (cylInterface_physical_iff n Θ₁ Θ₂ _).mp d.periodicBubbleFree
  tetrisImage := d.tetrisImage
  supportLiftEq := d.supportLiftEq
  connected := d.connected

/-- Physical defects and defects of the physical cylinder correspond bijectively, preserving
configuration and support. -/
def axisDefectCylEquiv (i : Fin 3) (φ : Cube → Bool) :
    AxisTorusDefect n Θ₁ Θ₂ i φ ≃ CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ where
  toFun := axisDefectToCyl
  invFun := cylToAxisDefect
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

theorem axisDefectCylEquiv_configuration {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectCylEquiv i φ d).configuration = d.configuration := rfl

theorem axisDefectCylEquiv_support {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectCylEquiv i φ d).support = d.support := rfl

theorem cylAxisDefectFamilySeparated_map {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hF : AxisDefectFamilySeparated F) :
    CylAxisDefectFamilySeparated (F.map (axisDefectCylEquiv i φ).toEmbedding) := by
  intro d hd e he hne q hq r hr
  obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  have hne' : d' ≠ e' := fun h => hne (by rw [h])
  exact hF d' hd' e' he' hne' q hq r hr

theorem axisDefectFamilySeparated_of_map {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ))
    (hF : CylAxisDefectFamilySeparated F) :
    AxisDefectFamilySeparated (F.map (axisDefectCylEquiv i φ).symm.toEmbedding) := by
  intro d hd e he hne q hq r hr
  obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  have hne' : d' ≠ e' := fun h => hne (by rw [h])
  exact hF d' hd' e' he' hne' q hq r hr

/-- Patch combination on the physical cylinder agrees with the physical patch combination. -/
theorem combineCylAxisDefectFamily_map {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hF : AxisDefectFamilySeparated F)
    (c : Cube) :
    combineCylAxisDefectFamily (physicalPeriods n Θ₁ Θ₂) i φ
      (F.map (axisDefectCylEquiv i φ).toEmbedding)
      (cylAxisDefectFamilySeparated_map F hF) c =
      combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c := by
  classical
  by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support
  · obtain ⟨d, hd, hc⟩ := h
    rw [combineAxisDefectFamily_eq_on_support F hF d hd c hc]
    have hdm : axisDefectCylEquiv i φ d ∈ F.map (axisDefectCylEquiv i φ).toEmbedding :=
      Finset.mem_map.mpr ⟨d, hd, rfl⟩
    have huniq : ∀ e, e ∈ F.map (axisDefectCylEquiv i φ).toEmbedding ∧
        (QuotientAddGroup.mk (axisPlanePoint i c) :
          CylAxisSquareTorus (physicalPeriods n Θ₁ Θ₂) i) ∈ e.support →
        e = axisDefectCylEquiv i φ d := by
      intro e he
      by_contra hne
      exact cylAxisDefectFamilySeparated_map F hF e he.1 _ hdm hne _ he.2 _ hc (Or.inl rfl)
    have hu : ∃! e, e ∈ F.map (axisDefectCylEquiv i φ).toEmbedding ∧
        (QuotientAddGroup.mk (axisPlanePoint i c) :
          CylAxisSquareTorus (physicalPeriods n Θ₁ Θ₂) i) ∈ e.support :=
      ⟨_, ⟨hdm, hc⟩, huniq⟩
    unfold combineCylAxisDefectFamily
    dsimp only
    split
    · change (Classical.choose hu).configuration c = d.configuration c
      exact congrArg (fun e : CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ => e.configuration c)
        (huniq _ (Classical.choose_spec hu).1)
    · rename_i hn
      exact False.elim (hn ⟨_, hdm, hc⟩)
  · push_neg at h
    rw [combineAxisDefectFamily_eq_off_support F hF c h]
    unfold combineCylAxisDefectFamily
    dsimp only
    split
    · rename_i hh
      obtain ⟨e, he, hec⟩ := hh
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
      exact False.elim (h d hd hec)
    · rfl

theorem combineCylAxisDefectFamily_congr {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}
    {i : Fin 3} {φ : Cube → Bool} {F F' : Finset (CylAxisDefect P i φ)}
    (h : F = F') (hF : CylAxisDefectFamilySeparated F) (hF' : CylAxisDefectFamilySeparated F')
    (c : Cube) :
    combineCylAxisDefectFamily P i φ F hF c = combineCylAxisDefectFamily P i φ F' hF' c := by
  subst h
  rfl

theorem combineAxisDefectFamily_map_symm {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ))
    (hF : CylAxisDefectFamilySeparated F) (c : Cube) :
    combineCylAxisDefectFamily (physicalPeriods n Θ₁ Θ₂) i φ F hF c =
      combineAxisDefectFamily n Θ₁ Θ₂ i φ (F.map (axisDefectCylEquiv i φ).symm.toEmbedding)
        (axisDefectFamilySeparated_of_map F hF) c := by
  have hmap : (F.map (axisDefectCylEquiv i φ).symm.toEmbedding).map
      (axisDefectCylEquiv i φ).toEmbedding = F := by
    ext d
    simp
  rw [combineCylAxisDefectFamily_congr hmap.symm hF
    (cylAxisDefectFamilySeparated_map _ (axisDefectFamilySeparated_of_map F hF)) c]
  exact combineCylAxisDefectFamily_map _ _ c

theorem axisDefectCylEquiv_map_symm {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) :
    (F.map (axisDefectCylEquiv i φ).toEmbedding).map
      (axisDefectCylEquiv i φ).symm.toEmbedding = F := by
  ext d
  simp

theorem axisDefectCylEquiv_symm_map {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect (physicalPeriods n Θ₁ Θ₂) i φ)) :
    (F.map (axisDefectCylEquiv i φ).symm.toEmbedding).map
      (axisDefectCylEquiv i φ).toEmbedding = F := by
  ext d
  simp

/-- An HMSOS surface is antitone in the second coordinate. -/
theorem antitoneIn1_of_hmsosSurface {σ : Cube → Bool} (hσ : IsHMSOSSurface σ) :
    AntitoneIn 1 σ := by
  intro c
  have hh := hσ.2 c.1 c.2.1
  change σ (c.1, c.2.1 + 1, c.2.2) ≤ σ c
  rw [hσ.1 (c.1, c.2.1 + 1) c.2.2, hσ.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1 + 1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := lt_of_lt_of_le hz hh
    simp [hz, hz']
  · simp [hz]

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- A physical two-step history is a two-step history of the physical cylinder. -/
def twoStepHistoryToCyl (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    CylTwoStepHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ where
  outerDefects := h.outerDefects.map (axisDefectCylEquiv 0 φ.1).toEmbedding
  outerSupportsNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact h.outerSupportsNonempty d' hd'
  outerSeparated := cylAxisDefectFamilySeparated_map _ h.outerSeparated
  intermediate := h.intermediate
  intermediatePeriodic := (cylSurface_physical_iff n Θ₁ Θ₂ _).mpr h.intermediatePeriodic
  intermediateHmsos := h.intermediateHmsos
  intermediateIsPatch := by
    funext c
    rw [combineCylAxisDefectFamily_map _ h.outerSeparated c, h.intermediateIsPatch]
  outerTetris := Or.inl h.outerTetris
  innerDefects := h.innerDefects.map (axisDefectCylEquiv 1 h.intermediate).toEmbedding
  innerSupportsNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact h.innerSupportsNonempty d' hd'
  innerSeparated := cylAxisDefectFamilySeparated_map _ h.innerSeparated
  finalSurface := h.finalSurface
  finalPeriodic := (cylSurface_physical_iff n Θ₁ Θ₂ _).mpr h.finalPeriodic
  finalSos := h.finalSos
  finalIsPatch := by
    funext c
    rw [combineCylAxisDefectFamily_map _ h.innerSeparated c, h.finalIsPatch]
  innerTetris := Or.inl h.innerTetris

/-- A two-step history of the physical cylinder is a physical two-step history. -/
def cylToTwoStepHistory (h : CylTwoStepHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ) :
    twoStepHistory n Θ₁ Θ₂ φ hφ where
  outerDefects := h.outerDefects.map (axisDefectCylEquiv 0 φ.1).symm.toEmbedding
  outerSupportsNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact h.outerSupportsNonempty d' hd'
  outerSeparated := axisDefectFamilySeparated_of_map _ h.outerSeparated
  intermediate := h.intermediate
  intermediatePeriodic := (cylSurface_physical_iff n Θ₁ Θ₂ _).mp h.intermediatePeriodic
  intermediateHmsos := h.intermediateHmsos
  intermediateIsPatch := by
    funext c
    rw [← combineAxisDefectFamily_map_symm _ h.outerSeparated c]
    exact congrFun h.intermediateIsPatch c
  outerTetris := h.outerTetris.elim id fun hid => by
    rw [hid]
    exact tetris_eq_self_of_antitone 0 φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 0) hφ.1
  innerDefects := h.innerDefects.map (axisDefectCylEquiv 1 h.intermediate).symm.toEmbedding
  innerSupportsNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact h.innerSupportsNonempty d' hd'
  innerSeparated := axisDefectFamilySeparated_of_map _ h.innerSeparated
  finalSurface := h.finalSurface
  finalPeriodic := (cylSurface_physical_iff n Θ₁ Θ₂ _).mp h.finalPeriodic
  finalSos := h.finalSos
  finalIsPatch := by
    funext c
    rw [← combineAxisDefectFamily_map_symm _ h.innerSeparated c]
    exact congrFun h.finalIsPatch c
  innerTetris := h.innerTetris.elim id fun hid => by
    rw [hid]
    obtain ⟨M, hM⟩ := (cylSurface_physical_iff n Θ₁ Θ₂ _).mp h.intermediatePeriodic
    exact tetris_eq_self_of_antitone 1 h.intermediate
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M h.intermediate hM 1)
      (antitoneIn1_of_hmsosSurface h.intermediateHmsos)

/-- Physical two-step histories and two-step histories of the physical cylinder correspond
bijectively. -/
def twoStepHistoryCylEquiv :
    twoStepHistory n Θ₁ Θ₂ φ hφ ≃ CylTwoStepHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ where
  toFun := twoStepHistoryToCyl
  invFun := cylToTwoStepHistory
  left_inv h := by
    cases h
    simp [cylToTwoStepHistory, twoStepHistoryToCyl, axisDefectCylEquiv_map_symm]
  right_inv h := by
    cases h
    simp [cylToTwoStepHistory, twoStepHistoryToCyl, axisDefectCylEquiv_symm_map]

/-- A physical complete history is a complete history of the physical cylinder. -/
def completeHistoryToCyl (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    CylCompleteHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ where
  lower := twoStepHistoryToCyl X.lower
  verticalDefects :=
    X.verticalDefects.map (axisDefectCylEquiv 2 X.lower.finalSurface).toEmbedding
  verticalNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact X.verticalNonempty d' hd'
  verticalSeparated := cylAxisDefectFamilySeparated_map _ X.verticalSeparated
  interface := X.interface
  interfaceAdmissible := (cylInterface_physical_iff n Θ₁ Θ₂ _).mpr X.interfaceAdmissible
  interfaceIsPatch := by
    funext c
    exact (congrFun X.interfaceIsPatch c).trans
      (combineCylAxisDefectFamily_map X.verticalDefects X.verticalSeparated c).symm
  verticalTetris := X.verticalTetris

/-- A complete history of the physical cylinder is a physical complete history. -/
def cylToCompleteHistory (Y : CylCompleteHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ) :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ where
  lower := cylToTwoStepHistory Y.lower
  verticalDefects :=
    Y.verticalDefects.map (axisDefectCylEquiv 2 Y.lower.finalSurface).symm.toEmbedding
  verticalNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact Y.verticalNonempty d' hd'
  verticalSeparated := axisDefectFamilySeparated_of_map _ Y.verticalSeparated
  interface := Y.interface
  interfaceAdmissible := (cylInterface_physical_iff n Θ₁ Θ₂ _).mp Y.interfaceAdmissible
  interfaceIsPatch := by
    funext c
    exact (congrFun Y.interfaceIsPatch c).trans
      (combineAxisDefectFamily_map_symm Y.verticalDefects Y.verticalSeparated c)
  verticalTetris := Y.verticalTetris

/-- Physical complete histories and complete histories of the physical cylinder correspond
bijectively. -/
def completeHistoryCylEquiv :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ ≃
      CylCompleteHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ where
  toFun := completeHistoryToCyl
  invFun := cylToCompleteHistory
  left_inv X := by
    obtain ⟨L, F, a1, a2, I, a3, a4, a5⟩ := X
    have key : ∀ (L' : twoStepHistory n Θ₁ Θ₂ φ hφ) (hL : L' = L)
        (F' : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 L'.finalSurface)) (hF' : HEq F' F),
        ∀ (b1 b2 b3 b4 b5),
        (CompleteInterfaceHistory.mk L' F' b1 b2 I b3 b4 b5 :
          CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) =
          CompleteInterfaceHistory.mk L F a1 a2 I a3 a4 a5 := by
      intro L' hL F' hF'
      subst hL
      cases eq_of_heq hF'
      intro b1 b2 b3 b4 b5
      rfl
    exact key _ ((twoStepHistoryCylEquiv).left_inv L)  _
      (heq_of_eq (axisDefectCylEquiv_map_symm F)) _ _ _ _ _
  right_inv Y := by
    obtain ⟨L, F, a1, a2, I, a3, a4, a5⟩ := Y
    have key : ∀ (L' : CylTwoStepHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ) (hL : L' = L)
        (F' : Finset (CylAxisDefect (physicalPeriods n Θ₁ Θ₂) 2 L'.finalSurface))
        (hF' : HEq F' F),
        ∀ (b1 b2 b3 b4 b5),
        (CylCompleteHistory.mk L' F' b1 b2 I b3 b4 b5 :
          CylCompleteHistory (physicalPeriods n Θ₁ Θ₂) φ.1 hφ) =
          CylCompleteHistory.mk L F a1 a2 I a3 a4 a5 := by
      intro L' hL F' hF'
      subst hL
      cases eq_of_heq hF'
      intro b1 b2 b3 b4 b5
      rfl
    exact key _ ((twoStepHistoryCylEquiv).right_inv L) _
      (heq_of_eq (axisDefectCylEquiv_symm_map F)) _ _ _ _ _

/-- The excess of a complete history is the excess of its image on the physical cylinder. -/
theorem completeHistoryCylEquiv_excess (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (completeHistoryCylEquiv X).excess = X.excess := by
  have hI : CylPeriodic (physicalPeriods n Θ₁ Θ₂) X.interface :=
    ((cylInterface_physical_iff n Θ₁ Θ₂ _).mpr X.interfaceAdmissible).1
  have hφp : CylPeriodic (physicalPeriods n Θ₁ Θ₂) φ.1 :=
    ((cylSurface_physical_iff n Θ₁ Θ₂ _).mpr φ.2).1
  have hdef : (completeHistoryCylEquiv X).excess =
      (cylEnergy (physicalPeriods n Θ₁ Θ₂) X.interface : ℝ) -
        cylEnergy (physicalPeriods n Θ₁ Θ₂) φ.1 := rfl
  rw [hdef, cylEnergy_physical_eq n Θ₁ Θ₂ _ hI, cylEnergy_physical_eq n Θ₁ Θ₂ _ hφp]
  rfl

/-- The excess of a lower history is the excess of its image on the physical cylinder. -/
theorem twoStepHistoryCylEquiv_excess (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (twoStepHistoryCylEquiv h).excess = h.excess := by
  have hφp : CylPeriodic (physicalPeriods n Θ₁ Θ₂) φ.1 :=
    ((cylSurface_physical_iff n Θ₁ Θ₂ _).mpr φ.2).1
  have h1 := ((cylSurface_physical_iff n Θ₁ Θ₂ _).mpr h.intermediatePeriodic).1
  have h2 := ((cylSurface_physical_iff n Θ₁ Θ₂ _).mpr h.finalPeriodic).1
  have hdef : (twoStepHistoryCylEquiv h).excess =
      ((cylEnergy (physicalPeriods n Θ₁ Θ₂) h.intermediate : ℝ) -
        cylEnergy (physicalPeriods n Θ₁ Θ₂) φ.1) +
      ((cylEnergy (physicalPeriods n Θ₁ Θ₂) h.finalSurface : ℝ) -
        cylEnergy (physicalPeriods n Θ₁ Θ₂) h.intermediate) := rfl
  rw [hdef, cylEnergy_physical_eq n Θ₁ Θ₂ _ h1, cylEnergy_physical_eq n Θ₁ Θ₂ _ hφp,
    cylEnergy_physical_eq n Θ₁ Θ₂ _ h2]
  rfl

end
end TiltedIsing.Impl.Interface
end

/-!
## Recovery at the physical lattice

For `P = physicalPeriods n Θ₁ Θ₂` (§3.1.3 [`sec:periodic-hmsos`]; §3.3.3 [`sec:interface-components`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]):

* `cylSurface_physical_iff`: `CylSurface P σ ↔ ∃ M, σ ∈ tiltedConfigs n Θ₁ Θ₂ M`.
* `cylInterface_physical_iff`: `CylInterface P σ ↔ ∃ M, σ ∈ tiltedConfigs n Θ₁ Θ₂ M ∧
  IsBubbleFree n Θ₁ Θ₂ M σ`.
* `cylEnergy_physical_eq`: for `P`-periodic `σ`, `cylEnergy P σ = isingEnergy n σ`.
* `axisDefectCylEquiv`, `twoStepHistoryCylEquiv`, `completeHistoryCylEquiv`: bijections between the
  physical carriers and the lattice-parametrized ones at `P`, with the same surfaces, defect
  configurations and supports (fieldwise), `combineCylAxisDefectFamily_map` for the patch
  combination, and `twoStepHistoryCylEquiv_excess`, `completeHistoryCylEquiv_excess` for the excess.

NOT proved here: that the footprint stack (`cylHistoryFootprint`, `cylInterfaceBaseFootprintComponents`,
`cylInterfaceExpandedFootprint`) corresponds under these bijections to the physical one.
-/
