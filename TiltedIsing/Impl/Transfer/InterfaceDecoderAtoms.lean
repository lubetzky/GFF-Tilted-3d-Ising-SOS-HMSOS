-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv
public import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction
public import TiltedIsing.Impl.Sos.SmallLocalityFibers

/-! # A complete history agrees with its atoms at every changed cube

The proof of Lemma 3.24 [`lem:interface-components`] (independent deletion and insertion of the isolated base
components) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]: the decoding reads each lower change and each
third-stage column from the geometric group that contains it).  For a complete history `X` over the
reference `phi` with isolated atoms `interfaceHistoryAtoms X`, this file proves the pointwise
correspondence between the lower stages of `X` and those of its atoms:

* stage 1: the intermediate surface of `X` differs from `phi` at `c` iff the intermediate surface of
  some atom does, and then they agree at `c` (`interfaceHistory_intermediate_ne_iff`);
* stage 2: the final lower surface of `X` differs from the intermediate surface of `X` at `c` iff the
  same holds for some atom, and then both lower surfaces agree with those of the atom at `c`
  (`interfaceHistory_final_ne_iff`).

The proofs use only the separated defect families (`combineAxisDefectFamily` equals a defect
configuration on the support of that defect) and the tetris image condition of a defect, which forces
two defects with equal configurations on a sorting line to have equal reference values on that line.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open scoped Classical

noncomputable section

section Sorting

/-- The Tetris image at a cube depends only on the fibre through it. -/
theorem tetris_eq_of_fiber_eq (i : Fin 3) (σ τ : Cube → Bool) (c : Cube)
    (h : ∀ z, σ (setCubeCoord c i z) = τ (setCubeCoord c i z)) :
    tetris i σ c = tetris i τ c := by
  unfold tetris
  have : fiber i σ c = fiber i τ c := funext h
  rw [this]

end Sorting

section XvsAtoms

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)

/-- The atoms of `X` are the isolated one-component histories of its base components. -/
theorem interfaceHistoryAtoms_eq_image :
    interfaceHistoryAtoms X = (interfaceBudgetBaseComponents X).image
      (interfaceBudgetIsolatedGroup X) := rfl

/-- The outer defects of the atoms partition the outer defects of `X`. -/
theorem interfaceHistoryAtoms_outer_union :
    (interfaceHistoryAtoms X).biUnion (fun a => a.history.lower.outerDefects) =
      X.lower.outerDefects :=
  interfaceBudgetDecomposeGroups_outer_union X

/-- **Stage 1, atom to history**: if an atom changes the intermediate surface at `c`, the history
has the same intermediate value at `c`. -/
theorem interfaceHistory_intermediate_of_atom
    {a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ} (ha : a ∈ interfaceHistoryAtoms X)
    (c : Cube) (h : a.history.lower.intermediate c ≠ φ.1 c) :
    X.lower.intermediate c = a.history.lower.intermediate c := by
  have hq : ∃ d ∈ a.history.lower.outerDefects,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support := by
    by_contra hno
    push Not at hno
    apply h
    rw [a.history.lower.intermediateIsPatch]
    exact combineAxisDefectFamily_eq_reference_of_no_support _ _ c hno
  obtain ⟨d, hd, hqd⟩ := hq
  have hdX : d ∈ X.lower.outerDefects := by
    rw [← interfaceHistoryAtoms_outer_union X]
    exact Finset.mem_biUnion.mpr ⟨a, ha, hd⟩
  rw [X.lower.intermediateIsPatch, a.history.lower.intermediateIsPatch,
    combineAxisDefectFamily_eq_configuration_of_support _ _ d hdX c hqd,
    combineAxisDefectFamily_eq_configuration_of_support _ _ d hd c hqd]

/-- **Stage 1, history to atom**: if the history changes the intermediate surface at `c`, some atom
has the same intermediate value at `c`. -/
theorem interfaceHistory_intermediate_to_atom (c : Cube)
    (h : X.lower.intermediate c ≠ φ.1 c) :
    ∃ a ∈ interfaceHistoryAtoms X, a.history.lower.intermediate c = X.lower.intermediate c := by
  have hq : ∃ d ∈ X.lower.outerDefects,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support := by
    by_contra hno
    push Not at hno
    apply h
    rw [X.lower.intermediateIsPatch]
    exact combineAxisDefectFamily_eq_reference_of_no_support _ _ c hno
  obtain ⟨d, hdX, hqd⟩ := hq
  have hd : d ∈ (interfaceHistoryAtoms X).biUnion (fun a => a.history.lower.outerDefects) := by
    rw [interfaceHistoryAtoms_outer_union X]
    exact hdX
  obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.mp hd
  refine ⟨a, ha, ?_⟩
  rw [X.lower.intermediateIsPatch, a.history.lower.intermediateIsPatch,
    combineAxisDefectFamily_eq_configuration_of_support _ _ d hdX c hqd,
    combineAxisDefectFamily_eq_configuration_of_support _ _ d hda c hqd]

/-- **Stage 1**: the history changes the intermediate surface at `c` iff an atom does. -/
theorem interfaceHistory_intermediate_ne_iff (c : Cube) :
    X.lower.intermediate c ≠ φ.1 c ↔
      ∃ a ∈ interfaceHistoryAtoms X, a.history.lower.intermediate c ≠ φ.1 c := by
  constructor
  · intro h
    obtain ⟨a, ha, hac⟩ := interfaceHistory_intermediate_to_atom X c h
    exact ⟨a, ha, by rw [hac]; exact h⟩
  · rintro ⟨a, ha, h⟩
    rw [interfaceHistory_intermediate_of_atom X ha c h]
    exact h

/-- The history of the atom of a base component is its isolated history. -/
theorem interfaceBudgetIsolatedGroup_history_eq
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBudgetIsolatedGroup X C).history = interfaceBudgetIsolatedHistory X C := rfl

/-- **Stage 2, history to atom**: if the history changes the final lower surface relative to the
intermediate surface at `c`, some atom has the same two values at `c`. -/
theorem interfaceHistory_final_to_atom (c : Cube)
    (h : X.lower.finalSurface c ≠ X.lower.intermediate c) :
    ∃ a ∈ interfaceHistoryAtoms X, a.history.lower.finalSurface c = X.lower.finalSurface c ∧
      a.history.lower.intermediate c = X.lower.intermediate c := by
  have hq : ∃ d ∈ X.lower.innerDefects,
      (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support := by
    by_contra hno
    push Not at hno
    apply h
    rw [X.lower.finalIsPatch]
    exact combineAxisDefectFamily_eq_reference_of_no_support _ _ c hno
  obtain ⟨d, hd, hqd⟩ := hq
  let dd : HistoryInnerDefect X.lower := ⟨d, hd⟩
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr dd)))
  have hC : C ∈ interfaceBudgetBaseComponents X := by
    simp [C, interfaceBudgetBaseComponents]
  obtain ⟨e, hesupp, hecfg⟩ := interfaceBudgetIsolatedHistory_innerDefect_of_source X dd
  have hqe : (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈
      e.val.support := by
    rw [hesupp]
    exact hqd
  refine ⟨interfaceBudgetIsolatedGroup X C, Finset.mem_image.mpr ⟨C, hC, rfl⟩, ?_, ?_⟩
  · have h1 : (interfaceBudgetIsolatedGroup X C).history.lower.finalSurface c =
        e.val.configuration c := by
      rw [interfaceBudgetIsolatedGroup_history_eq,
        (interfaceBudgetIsolatedHistory X C).lower.finalIsPatch]
      exact combineAxisDefectFamily_eq_configuration_of_support _ _ e.val e.property c hqe
    have h2 : X.lower.finalSurface c = d.configuration c := by
      rw [X.lower.finalIsPatch]
      exact combineAxisDefectFamily_eq_configuration_of_support _ _ d hd c hqd
    rw [h1, h2]
    exact hecfg c hqd
  · have hfib : ∀ z, e.val.configuration (setCubeCoord c 1 z) =
        d.configuration (setCubeCoord c 1 z) := by
      intro z
      apply hecfg
      change (QuotientAddGroup.mk (axisPlanePoint 1 (setCubeCoord c 1 z)) :
        AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support
      rw [axisPlanePoint_setCubeCoord]
      exact hqd
    have h3 := tetris_eq_of_fiber_eq 1 e.val.configuration d.configuration c hfib
    have h4 := congrFun e.val.tetrisImage c
    have h5 := congrFun d.tetrisImage c
    rw [h3, h5] at h4
    exact h4.symm

/-- **Stage 2, atom to history**: if an atom changes its final lower surface relative to its
intermediate surface at `c`, the history has the same two values at `c`. -/
theorem interfaceHistory_final_of_atom
    {a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ} (ha : a ∈ interfaceHistoryAtoms X)
    (c : Cube) (h : a.history.lower.finalSurface c ≠ a.history.lower.intermediate c) :
    X.lower.finalSurface c = a.history.lower.finalSurface c ∧
      X.lower.intermediate c = a.history.lower.intermediate c := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
  have hq : ∃ e ∈ (interfaceBudgetIsolatedHistory X C).lower.innerDefects,
      (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ e.support := by
    by_contra hno
    push Not at hno
    apply h
    rw [interfaceBudgetIsolatedGroup_history_eq,
      (interfaceBudgetIsolatedHistory X C).lower.finalIsPatch]
    exact combineAxisDefectFamily_eq_reference_of_no_support _ _ c hno
  obtain ⟨e, he, hqe⟩ := hq
  obtain ⟨d, -, hesupp, hecfg⟩ := interfaceBudgetIsolatedHistory_innerDefect_to_source X C ⟨e, he⟩
  have hqd : (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈
      d.val.support := by
    rw [← hesupp]
    exact hqe
  have h1 : (interfaceBudgetIsolatedGroup X C).history.lower.finalSurface c = e.configuration c := by
    rw [interfaceBudgetIsolatedGroup_history_eq,
      (interfaceBudgetIsolatedHistory X C).lower.finalIsPatch]
    exact combineAxisDefectFamily_eq_configuration_of_support _ _ e he c hqe
  have h2 : X.lower.finalSurface c = d.val.configuration c := by
    rw [X.lower.finalIsPatch]
    exact combineAxisDefectFamily_eq_configuration_of_support _ _ d.val d.property c hqd
  have hfib : ∀ z, e.configuration (setCubeCoord c 1 z) =
      d.val.configuration (setCubeCoord c 1 z) := by
    intro z
    apply hecfg
    change (QuotientAddGroup.mk (axisPlanePoint 1 (setCubeCoord c 1 z)) :
      AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.val.support
    rw [axisPlanePoint_setCubeCoord]
    exact hqd
  have h3 := tetris_eq_of_fiber_eq 1 e.configuration d.val.configuration c hfib
  have h4 := congrFun e.tetrisImage c
  have h5 := congrFun d.val.tetrisImage c
  rw [h3, h5] at h4
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    exact (hecfg c hqd).symm
  · rw [interfaceBudgetIsolatedGroup_history_eq]
    exact h4

/-- **Stage 2**: the history changes the final lower surface relative to the intermediate surface at
`c` iff an atom does. -/
theorem interfaceHistory_final_ne_iff (c : Cube) :
    X.lower.finalSurface c ≠ X.lower.intermediate c ↔
      ∃ a ∈ interfaceHistoryAtoms X,
        a.history.lower.finalSurface c ≠ a.history.lower.intermediate c := by
  constructor
  · intro h
    obtain ⟨a, ha, h1, h2⟩ := interfaceHistory_final_to_atom X c h
    exact ⟨a, ha, by rw [h1, h2]; exact h⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨h1, h2⟩ := interfaceHistory_final_of_atom X ha c h
    rw [h1, h2]
    exact h

end XvsAtoms

/-! ## Statement

Source: the proof of Lemma 3.24 [`lem:interface-components`] (independent deletion and insertion of isolated base components) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
Lean: `interfaceHistory_intermediate_ne_iff`, `interfaceHistory_final_ne_iff`.  Quantifiers: any reference
`phi`, any complete history `X` over it, any cube `c`.  No premises.  Conclusion: `X.lower.intermediate c ≠ phi c`
iff some atom of `interfaceHistoryAtoms X` changes `c` at stage 1; `X.lower.finalSurface c ≠ X.lower.intermediate c`
iff some atom changes `c` at stage 2.  Constants: none.  Third-stage analogue NOT proved. -/

end

end TiltedIsing.Impl.Transfer

end
