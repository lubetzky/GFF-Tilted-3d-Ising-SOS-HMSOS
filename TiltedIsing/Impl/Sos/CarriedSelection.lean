-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedStageEnergy
public import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Restriction to arbitrary collections of carried SOS components

§3.2.1 [`sec:sos-histories`]. The selected components are represented by a predicate on
the actual connected components of `historyOverlapGraph`. This module proves
the recomputed intermediate and exact retained energy identities; conversion
of the inner states into defects over the recomputed intermediate remains a
separate construction.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A separated family of inverse-step configurations with one common Tetris image patches
to another inverse-step configuration with that same image. This is the exact outer
factorization used when a collection of components is retained (§3.2.1 [`sec:sos-histories`]). -/
theorem combineAxisDefectFamily_tetrisImage
    (i : Fin 3) (τ : PeriodicTorusSurface n Θ₁ Θ₂)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
    (hD : AxisDefectFamilySeparated D)
    (hτ : tetris i τ.1 = τ.1)
    (himage : ∀ d ∈ D, tetris i d.configuration = τ.1) :
    tetris i (combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD) = τ.1 := by
  have hperiodic := rebaseAxisDefectPatch_periodic D hD τ
  have hpatch : rebaseAxisDefectPatch D hD τ.1 =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq D hD τ.1 c rfl
  rw [← hpatch]
  let K := rebaseAxisDefectPatch D hD τ.1
  have hKperiodic : ∃ M : ℕ, K ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [K] using hperiodic
  have hKends : HasFiberEnds i K :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hKperiodic.choose K
      hKperiodic.choose_spec i
  funext c
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  by_cases hq : ∃ d, d ∈ D ∧ q ∈ d.support
  · obtain ⟨d, hd, hds⟩ := hq
    have hfib : fiber i K c = fiber i d.configuration c := by
      funext z
      let c' := setCubeCoord c i z
      have hplane : axisPlanePoint i c' = axisPlanePoint i c := by
        fin_cases i <;> rfl
      have hsupport : axisPlanePoint i c' ∈ axisSupportLift i d.support := by
        change (QuotientAddGroup.mk (axisPlanePoint i c') :
          AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
        simpa [q, c', hplane] using hds
      exact rebaseAxisDefectPatch_eq_on_support D hD τ.1 d hd c' hsupport
    have hdend : HasFiberEnds i d.configuration :=
      hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ d.periodicBubbleFree.choose
        d.configuration d.periodicBubbleFree.choose_spec.1 i
    calc
      tetris i K c = tetris i d.configuration c := by
        rw [tetris_apply i K hKends c, tetris_apply i d.configuration hdend c, hfib]
      _ = τ.1 c := congrFun (himage d hd) c
  · have hfib : fiber i K c = fiber i τ.1 c := by
      funext z
      let c' := setCubeCoord c i z
      have hplane : axisPlanePoint i c' = axisPlanePoint i c := by
        fin_cases i <;> rfl
      have hnone : ∀ d ∈ D, axisPlanePoint i c' ∉ axisSupportLift i d.support := by
        intro d hd hds
        apply hq ⟨d, hd, ?_⟩
        change (QuotientAddGroup.mk (axisPlanePoint i c') :
          AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support at hds
        simpa [q, c', hplane] using hds
      have hKpoint : K c' = τ.1 c' := by
        calc
          K c' = combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD c' :=
            congrFun hpatch c'
          _ = τ.1 c' := combineAxisDefectFamily_eq_off_support D hD c' hnone
      exact hKpoint
    have hτend : HasFiberEnds i τ.1 :=
      hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ τ.property.choose τ.1
        τ.property.choose_spec i
    calc
      tetris i K c = tetris i τ.1 c := by
        rw [tetris_apply i K hKends c, tetris_apply i τ.1 hτend c, hfib]
      _ = τ.1 c := congrFun hτ c

/-- Outer defects whose actual history-overlap component is selected. -/
def sosSelectedOuterSubfamily (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :=
  h.outerDefects.filter (fun a => ∃ ha : a ∈ h.outerDefects,
    keep ((historyOverlapGraph h).connectedComponentMk
      (Sum.inl (⟨a, ha⟩ : HistoryOuterDefect h))))

/-- Inner defects whose actual history-overlap component is selected. -/
def sosSelectedInnerSubfamily (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :=
  h.innerDefects.filter (fun g => ∃ hg : g ∈ h.innerDefects,
    keep ((historyOverlapGraph h).connectedComponentMk
      (Sum.inr (⟨g, hg⟩ : HistoryInnerDefect h))))

theorem sosSelectedOuterSubfamily_separated (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    AxisDefectFamilySeparated (sosSelectedOuterSubfamily h keep) := by
  intro d hd e he hne
  exact h.outerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

theorem sosSelectedInnerSubfamily_separated (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    AxisDefectFamilySeparated (sosSelectedInnerSubfamily h keep) := by
  intro d hd e he hne
  exact h.innerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

/-- The first-stage patch after retaining an arbitrary collection of actual history components. -/
def sosSelectedIntermediate (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) : Cube → Bool :=
  combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 (sosSelectedOuterSubfamily h keep)
    (sosSelectedOuterSubfamily_separated h keep)

/-- If a compatible family of direction-zero defects is retained, its recomputed intermediate
still maps to the fixed monotone reference under `tetris 0`. -/
theorem sosSelectedIntermediate_tetrisImage (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    tetris 0 (sosSelectedIntermediate h keep) = φ.1 := by
  apply combineAxisDefectFamily_tetrisImage 0 φ
    (sosSelectedOuterSubfamily h keep) (sosSelectedOuterSubfamily_separated h keep)
  · exact tetris_eq_self_of_antitone 0 φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1 φ.property.choose_spec 0)
      hφ.1
  · intro d hd
    exact d.tetrisImage

/-- The second-stage patch after retaining the same collection of actual history components. -/
def sosSelectedFinal (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) : Cube → Bool :=
  rebaseAxisDefectPatch (sosSelectedInnerSubfamily h keep)
    (sosSelectedInnerSubfamily_separated h keep)
    (sosSelectedIntermediate h keep)

theorem sosSelectedIntermediate_periodic (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    ∃ M : ℕ, sosSelectedIntermediate h keep ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  have hp := rebaseAxisDefectPatch_periodic (sosSelectedOuterSubfamily h keep)
    (sosSelectedOuterSubfamily_separated h keep) φ
  have he : rebaseAxisDefectPatch (sosSelectedOuterSubfamily h keep)
      (sosSelectedOuterSubfamily_separated h keep) φ.1 = sosSelectedIntermediate h keep := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl
  rw [he] at hp
  exact hp

/-- On the two-square neighborhood of a retained inner defect, recomputing the
intermediate surface from any selected set of whole components leaves the old
reference unchanged (§3.2.1 [`sec:sos-histories`]). -/
theorem sosSelectedIntermediate_eq_on_retainedInnerNeighborhood
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : HistoryInnerDefect h)
    (hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g))) :
    ∀ c : Cube, axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
      sosSelectedIntermediate h keep c = h.intermediate c := by
  intro c hc
  rw [h.intermediateIsPatch]
  apply combineAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.filter_subset _ _
  · intro a ha hchange
    have hsame := historyOuter_innerNeighborhood_same_component h g ⟨a, ha⟩ c hc hchange
    have hkeepOuter : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inl
        (⟨a, ha⟩ : HistoryOuterDefect h))) := by
      rw [hsame]
      exact hkeep
    exact Finset.mem_filter.mpr ⟨ha, ha, hkeepOuter⟩

/-- Exact first-stage energy after selecting arbitrary whole history components. -/
theorem sosSelectedIntermediate_energy (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      ∑ d ∈ sosSelectedOuterSubfamily h keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n φ.1) := by
  have he := combineAxisDefectFamily_energy φ (sosSelectedOuterSubfamily h keep)
    (sosSelectedOuterSubfamily_separated h keep)
  exact_mod_cast he

/-- Exact second-stage energy after selection. Each retained inner support
sees the old intermediate on its whole incident-bond neighborhood. -/
theorem sosSelectedFinal_energy (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (sosSelectedFinal h keep) : ℝ) -
        TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) =
      ∑ d ∈ sosSelectedInnerSubfamily h keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n h.intermediate) := by
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨h.intermediate, h.intermediatePeriodic⟩
  let τ' : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨sosSelectedIntermediate h keep, sosSelectedIntermediate_periodic h keep⟩
  have he := rebaseAxisDefectPatch_energy_of_reference_eq τ τ'
    (sosSelectedInnerSubfamily h keep) (sosSelectedInnerSubfamily_separated h keep) (by
      intro d hd b ht
      have hnb := axisBondColumns_mem_nbhd2 1 (axisSupportLift 1 d.support) b ht
      let g : HistoryInnerDefect h := ⟨d, (Finset.mem_filter.mp hd).1⟩
      obtain ⟨hg, hkeep⟩ := (Finset.mem_filter.mp hd).2
      have hlocal := sosSelectedIntermediate_eq_on_retainedInnerNeighborhood h keep g hkeep
      exact ⟨hlocal b.1 hnb.1, hlocal _ hnb.2⟩)
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) he
  simpa [τ, τ', sosSelectedFinal] using hcast

end
end TiltedIsing.Impl.Sos

end
