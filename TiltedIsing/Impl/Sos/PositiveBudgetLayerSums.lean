-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerWindowCorrespondence
public import TiltedIsing.Impl.Tetris.SortingIteration

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

theorem sosBudget_graph_antitone (σ : Cube → Bool) (h : IsGraphConfiguration σ) :
    AntitoneIn 2 σ := by
  intro c
  change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ c
  rw [h (c.1, c.2.1) (c.2.2 + 1), h (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
    simp [hz, hz']
  · simp [hz]

theorem sosBudget_hmsos_antitone (σ : Cube → Bool) (h : IsHMSOSSurface σ) :
    AntitoneIn 1 σ := by
  intro c
  change σ (c.1, c.2.1 + 1, c.2.2) ≤ σ c
  rw [h.1 (c.1, c.2.1 + 1) c.2.2, h.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1 + 1)
  · have hz' := lt_of_lt_of_le hz (h.2 c.1 c.2.1)
    simp [hz, hz']
  · simp [hz]

/-- The empty inner family over an actual outer history layer. Its final surface is the
intermediate HMSOS surface itself (Definition 3.13 [`def:two-step-history`]). -/
noncomputable def sosOuterLayerEmptyInner {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) : SosInnerHistoryLayer O where
  innerDefects := ∅
  innerSupportsNonempty := by simp
  innerSeparated := by intro d hd; simp at hd
  finalSurface := O.intermediate
  finalPeriodic := O.intermediatePeriodic
  finalSos := sosBudget_graph_antitone _ O.intermediateHmsos.1
  finalIsPatch := by
    funext c
    simp [combineAxisDefectFamily]
  innerTetris := axisConfigTetris_eq_self_of_antitone 1
    (Classical.choose O.intermediatePeriodic) O.intermediate
    (Classical.choose_spec O.intermediatePeriodic) (sosBudget_hmsos_antitone _ O.intermediateHmsos)

/-- Quotient family of an outer layer; the empty inner history removes any dependence on a
choice of inner defects from the outer encoding. -/
noncomputable def sosBudgetOuterQuotientFamily {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) :
    {F : Finset (SosAxisQuotientDefectCode 0 (sosOuterLayerQuotientHeight φ)) //
      sosQuotientAxisFamilySeparated F} :=
  sosOuterLayerQuotientFamilyEquiv O (sosOuterLayerEmptyInner O)
    ⟨sosOuterLayerGoodDefects O (sosOuterLayerEmptyInner O),
      sosOuterLayerGoodDefects_separated O (sosOuterLayerEmptyInner O)⟩

/-- Quotient family of an inner layer, using the existing defect-family equivalence. -/
noncomputable def sosBudgetInnerQuotientFamily {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    {F : Finset (SosAxisQuotientDefectCode 1 (sosInnerLayerQuotientHeight O)) //
      sosQuotientAxisFamilySeparated F} :=
  sosInnerLayerQuotientFamilyEquiv O I
    ⟨sosInnerLayerGoodDefects O I, sosInnerLayerGoodDefects_separated O I⟩

private theorem goodFinset_image {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hn : ∀ d ∈ F, d.support.Nonempty)
    (ha : ∀ d ∈ F, AntitoneIn 1 (axisRotatedConfig i d.configuration)) :
    (sosActualAxisGoodFinset F hn ha).image Subtype.val = F := by
  classical
  simp [sosActualAxisGoodFinset, Finset.image_image, Function.comp_def]

/-- An outer layer is determined by its actual defect family: the intermediate surface is its
specified patch insertion. -/
theorem sosOuterHistoryLayer_ext {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {O P : SosOuterHistoryLayer φ hφ} (he : O.outerDefects = P.outerDefects) : O = P := by
  rcases O with ⟨a, an, ase, b, bp, bh, hb, bt⟩
  rcases P with ⟨a', an', ase', b', bp', bh', hb', bt'⟩
  dsimp only at he
  subst a'
  subst b
  subst b'
  rfl

/-- An inner layer is determined by its actual defect family: its final surface is the specified
patch insertion. -/
theorem sosInnerHistoryLayer_ext {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {O : SosOuterHistoryLayer φ hφ} {I J : SosInnerHistoryLayer O}
    (he : I.innerDefects = J.innerDefects) : I = J := by
  rcases I with ⟨a, an, ase, b, bp, bh, hb, bt⟩
  rcases J with ⟨a', an', ase', b', bp', bh', hb', bt'⟩
  dsimp only at he
  subst a'
  subst b
  subst b'
  rfl

/-- The outer quotient encoding has no multiplicities. -/
theorem sosBudgetOuterQuotientFamily_injective {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    Function.Injective (sosBudgetOuterQuotientFamily (φ := φ) (hφ := hφ)) := by
  intro O P he
  have hg := (sosAxisDefectFamilyEquiv (Or.inl rfl)
    (sosOuterLayerQuotientHeight φ) (sosOuterLayerQuotientHeight_reference φ hφ)
    (sosOuterLayerQuotientHeight_defect hφ)).injective he
  have hf := congrArg (fun F => F.1.image Subtype.val) hg
  simp only [sosOuterLayerGoodDefects, goodFinset_image] at hf
  exact sosOuterHistoryLayer_ext hf

/-- The inner quotient encoding has no multiplicities. -/
theorem sosBudgetInnerQuotientFamily_injective {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) :
    Function.Injective (sosBudgetInnerQuotientFamily O) := by
  intro I J he
  have hg := (sosAxisDefectFamilyEquiv (Or.inr rfl)
    (sosInnerLayerQuotientHeight O) (sosInnerLayerQuotientHeight_reference O)
    (sosInnerLayerQuotientHeight_defect O)).injective he
  have hf := congrArg (fun F => F.1.image Subtype.val) hg
  simp only [sosInnerLayerGoodDefects, goodFinset_image] at hf
  exact sosInnerHistoryLayer_ext hf

end TiltedIsing.Impl.Sos

end
