-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalDatum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Finite complete words and the canonical labelled color fibers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_smul_conditional {E : Type*} [AddCommGroup E]
    [Module ℂ E] (a : ℂ) (P : Prop) [Decidable P] (x : P → E) :
    a • (if h : P then x h else 0) = (if h : P then a • x h else 0) := by
  by_cases h : P
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, smul_zero]

/-- A complete finite connected degree tuple is reindexed by the
original retained selections and color masks. The expansion includes
the empty retained selection, including in the one-vertex order. -/
theorem vacuumPlanarSpatial_completeDegree_eq_colorSelections
    {r m d : ℕ} {X : Type*} [Fintype X] (C : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i))
    (c : (i : Fin (r+1)) → (Fin (f i) → JetLeg × X) → ℂ)
    (b w : JetLeg × X → Fin m) (v : JetLeg × X → GeneratorSpace d) :
    let slot := jetKernelOneStepInputEnum f
    let color (y : (i : Fin (r+1)) → Fin (f i) → JetLeg × X) :=
      fun i j => decide ((y i j).1.1.val % 2 = 0)
    let Y := (i : Fin (r+1)) → Fin (f i) → JetLeg × X
    (∑ y : Y, (∏ i, c i (y i)) •
      finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily (fun i => List.ofFn (y i)))
        ((fun l : JetLeg × X => decide (l.1.1.val % 2 = 0)) ∘
          firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
        (b ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
        (w ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
        (v ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))) =
      ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i+1))},
        ∑ S : JetKernelOneStepSelections f e.val,
          ∑ k : (i : Fin (r+1)) → Fin (f i) → Bool,
            ∑ y : Y, if color y = k then
              let coord := fun j => y (slot.symm j).1 (slot.symm j).2
              let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (k i j))
              if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
                (∏ i, c i (y i)) • finiteVolumeBBFChoicePolynomial C
                  (jetKernelOneStepInputFamily f) role h (b ∘ coord) (w ∘ coord) (v ∘ coord)
              else 0
            else 0 := by
  classical
  intro slot color Y
  let T (S : (i : Fin (r+1)) → Finset (Fin (f i))) (y : Y) :=
    let coord := fun j => y (slot.symm j).1 (slot.symm j).2
    let role := firstTreeChoiceRole ((fun l : JetLeg × X => decide (l.1.1.val % 2 = 0)) ∘ coord)
      ((Finset.univ.sigma S).map slot.toEmbedding)ᶜ
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      (∏ i, c i (y i)) • finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily f) role h (b ∘ coord) (w ∘ coord) (v ∘ coord)
    else 0
  have hEntry (y : Y) :
      (∏ i, c i (y i)) •
        finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily (fun i => List.ofFn (y i)))
          ((fun l : JetLeg × X => decide (l.1.1.val % 2 = 0)) ∘
            firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (b ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (w ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (v ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i))) =
        ∑ S, T S y := by
    rw [finiteVolumeBBFWordPolynomial_ofFn C f hf y, finiteVolumeBBFWordPolynomial_eq_retained_sum
      C _ f slot, Finset.smul_sum]
    rw [← (finiteVolumeBBFRetainedSelectionEquiv f).symm.sum_comp (fun S => T S y),
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S _
    have hS : (finiteVolumeBBFRetainedSelectionEquiv f).symm ⟨e,S⟩ = fun i => (S i).val := rfl
    rw [hS]
    exact vacuumPlanarSpatial_smul_conditional _ _ _
  simp_rw [hEntry]
  rw [finiteVolumeBBF_sum_retained_color f color T]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : color y = k
  · simp only [ite_eq_left hy]
    have hr := finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)
    have hc := finiteVolumeBBF_inputRole_eq_of_color S (fun i j => (y i j).1) k
      (fun i j => congrFun (congrFun hy i) j)
    dsimp only [T]
    exact congrArg (fun role => if h : firstTreeRoleCount role .fastWhite =
        firstTreeRoleCount role .fastBlack then
        (∏ i, c i (y i)) • finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily f) role h
          (b ∘ fun j => y (slot.symm j).1 (slot.symm j).2)
          (w ∘ fun j => y (slot.symm j).1 (slot.symm j).2)
          (v ∘ fun j => y (slot.symm j).1 (slot.symm j).2)
      else 0) (hr.trans hc)
  · simp only [ite_eq_right hy]

end TiltedIsing.Impl.RG.Packet3

