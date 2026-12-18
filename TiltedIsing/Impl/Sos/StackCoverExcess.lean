-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCover
public import TiltedIsing.Impl.Interface.BaseComponents
public import TiltedIsing.Impl.Tetris.StepExcess

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface

/-- The one-step excess of a periodic axis defect, taken from stepExcess on its actual
configuration and sorting direction (§3.2 [`sec:sos`]). -/
noncomputable def axisTorusDefectExcess {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : ℕ :=
  (stepExcess n Θ₁ Θ₂ (Classical.choose d.periodicBubbleFree) d.configuration
    (Classical.choose_spec d.periodicBubbleFree).1 i).1

/-- The value of an axis-defect excess is the per-cell Ising energy drop across its Tetris move.
-/
theorem axisTorusDefectExcess_eq {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisTorusDefectExcess d : ℝ) =
      (TiltedIsing.isingEnergy n d.configuration : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ) := by
  let E := stepExcess n Θ₁ Θ₂ (Classical.choose d.periodicBubbleFree)
    d.configuration (Classical.choose_spec d.periodicBubbleFree).1 i
  have hE := E.2
  have himg : TiltedIsing.isingEnergy n (tetris i d.configuration) =
      TiltedIsing.isingEnergy n φ := congrArg (TiltedIsing.isingEnergy n) d.tetrisImage
  have hEreal : (E.1 : ℝ) +
      (TiltedIsing.isingEnergy n (tetris i d.configuration) : ℝ) =
        (TiltedIsing.isingEnergy n d.configuration : ℝ) := by exact_mod_cast hE
  have hEreal' : (E.1 : ℝ) + (TiltedIsing.isingEnergy n φ : ℝ) =
      (TiltedIsing.isingEnergy n d.configuration : ℝ) := by rw [← himg]; exact hEreal
  change (E.1 : ℝ) = _
  linarith [hEreal']

/-- The excess assigned to one actual outer or inner defect occurrence in the canonical
two-step history. The value is the isolated-modification energy drop. -/
noncomputable def sosHistoryMemberExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : Interface.HistoryDefect h) : ℝ :=
  Sum.elim
    (fun a => (axisTorusDefectExcess a.1 : ℝ))
    (fun g => (axisTorusDefectExcess g.1 : ℝ)) d

/-- The stage-i excess of one canonical history component is the sum of the isolated
modification excesses of its stage-i defects. Here stage 0 is the outer family and stage 1
is the inner family. This is the allocation of
(§3.2.3 [`sec:sos-positive-expansion`]). -/
noncomputable def sosComponentExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) (i : Fin 2) : ℝ := by
  classical
  exact ∑ d : Interface.HistoryDefect h,
    if d ∈ C.supp then
      match i.val, d with
      | 0, Sum.inl a => (axisTorusDefectExcess a.1 : ℝ)
      | 1, Sum.inr g => (axisTorusDefectExcess g.1 : ℝ)
      | _, _ => 0
    else 0

/-- The total two-stage excess allocated to one canonical history component. -/
noncomputable def sosComponentTotalExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) : ℝ :=
  sosComponentExcess h C 0 + sosComponentExcess h C 1

/-- On each defect, the stepExcess value agrees with the energy-difference summand. -/
theorem sosHistoryMemberExcess_eq_historyDefectExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : Interface.HistoryDefect h) :
    sosHistoryMemberExcess h d = Interface.historyDefectExcess h d := by
  cases d with
  | inl a =>
      exact axisTorusDefectExcess_eq a.1
  | inr g =>
      exact axisTorusDefectExcess_eq g.1

/-- The outer and inner allocations add to the canonical component excess. -/
theorem sosComponentTotalExcess_eq_historyComponentExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosComponentTotalExcess h C = Interface.historyComponentExcess h C := by
  classical
  unfold sosComponentTotalExcess sosComponentExcess Interface.historyComponentExcess
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hmem : d ∈ C.supp
  · simp only [if_pos hmem]
    cases d with
    | inl a => simp [Interface.historyDefectExcess, axisTorusDefectExcess_eq]
    | inr g => simp [Interface.historyDefectExcess, axisTorusDefectExcess_eq]
  · simp [hmem]

/-- The component allocation is exactly the sum over the actual outer and inner defect
members carried by the canonical graph component. This is the unconditional component-local
excess identity used as `hExcessSum` in the stack-cover count
(§3.2.3 [`sec:sos-positive-expansion`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def sosComponentMemberExcessSum {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) : ℝ := by
  classical
  exact ∑ d : Interface.HistoryDefect h,
    if d ∈ C.supp then sosHistoryMemberExcess h d else 0

theorem sosComponentTotalExcess_eq_sum_memberExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosComponentTotalExcess h C = sosComponentMemberExcessSum h C := by
  classical
  rw [sosComponentTotalExcess_eq_historyComponentExcess]
  unfold Interface.historyComponentExcess
  unfold sosComponentMemberExcessSum
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hmem : d ∈ C.supp
  · simp [hmem, sosHistoryMemberExcess_eq_historyDefectExcess]
  · simp [hmem]

/-- Summing the canonical component excesses counts every outer and inner history defect exactly
once. This is the component-indexed enumeration in the source additivity argument. -/
theorem historyComponentExcess_sum_eq_memberExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∑ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      Interface.historyComponentExcess h C) =
      ∑ d : Interface.HistoryDefect h, Interface.historyDefectExcess h d := by
  classical
  unfold Interface.historyComponentExcess
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

/-- The canonical component allocation sums to the two-step history excess once the two
isolated-family energy factorizations are supplied. The hypotheses are exactly the remaining
stage-additivity statements; this helper is not the unconditional source additivity lemma. -/
theorem sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_stageAdditivity
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hOuter : (∑ a : Interface.HistoryOuterDefect h,
        (axisTorusDefectExcess a.1 : ℝ)) =
      (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
        TiltedIsing.isingEnergy n φ.1)
    (hInner : (∑ g : Interface.HistoryInnerDefect h,
        (axisTorusDefectExcess g.1 : ℝ)) =
      (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
        TiltedIsing.isingEnergy n h.intermediate) :
    (∑ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      sosComponentTotalExcess h C) = h.excess := by
  classical
  have hOuter' :
      (∑ a : Interface.HistoryOuterDefect h,
        Interface.historyDefectExcess h (Sum.inl a)) =
      (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
        TiltedIsing.isingEnergy n φ.1 := by
    simpa only [Interface.historyDefectExcess, Sum.elim_inl,
      axisTorusDefectExcess_eq] using hOuter
  have hInner' :
      (∑ g : Interface.HistoryInnerDefect h,
        Interface.historyDefectExcess h (Sum.inr g)) =
      (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
        TiltedIsing.isingEnergy n h.intermediate := by
    simpa only [Interface.historyDefectExcess, Sum.elim_inr,
      axisTorusDefectExcess_eq] using hInner
  calc
    _ = ∑ d : Interface.HistoryDefect h, Interface.historyDefectExcess h d := by
      simp_rw [sosComponentTotalExcess_eq_historyComponentExcess h]
      unfold Interface.historyComponentExcess
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    _ = h.excess := by
      rw [Fintype.sum_sum_type, hOuter', hInner']
      simp [twoStepHistory.excess]

/-!
## Def:sos-component-excess

```lean
noncomputable def sosComponentExcess {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent) (i: Fin 2): ℝ
```

* The two-step history is h; its intermediate surface and outer/inner defect families are
 fields of twoStepHistory.
* The history component quantifier is C, a connected component of the canonical
 historyOverlapGraph h.
* The stage quantifier is i: Fin 2; 0 selects the outer family and 1 the inner family.
* The conclusion, the stage excess carried by C, is the finite sum in the definition over
 exactly the stage-i defects of C, each valued by its isolated stepExcess.
* The allocation of E₁(C) and E₂(C) to individual
 defects is supplied here; the TeX itself does not define that split.

The component enumeration helper historyComponentExcess_sum_eq_memberExcess also prints
[propext, choice, Quot.sound]. A further equality of the sum with
twoStepHistory.excess is provided by
sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_stageAdditivity when the two separated
quotient patch-family energy additivity statements are supplied. Those stage factorizations are hypotheses of this helper, which does not by itself prove
the unconditional source additivity claim.

Statement for the component-local excess sum:

```lean
noncomputable def sosComponentMemberExcessSum {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent): ℝ

theorem sosComponentTotalExcess_eq_sum_memberExcess {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent):
 sosComponentTotalExcess h C = sosComponentMemberExcessSum h C
```

* The actual history is `h`; its two defect families are disjoint-sum indexed by
 `Interface.HistoryDefect h`.
* The component quantifier is `C`, a connected component of the canonical overlap graph.
* The component-local defect selection is `d ∈ C.supp` in the body of
 `sosComponentMemberExcessSum`.
* Each selected defect contributes its isolated step excess via `sosHistoryMemberExcess`.
* The conclusion equates that sum with `sosComponentTotalExcess h C`, i.e. The sum of
 outer and inner component allocations. This is a component-local identity; equating the total
 across all defects to `h.excess` still needs stage energy additivity.

```text
[propext, choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Sos

end

