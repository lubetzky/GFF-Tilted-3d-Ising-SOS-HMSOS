-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedDegreeSum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Retained sets and colour sectors of the mixed bare BBF term -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- At fixed even lengths the signed weighted BBF sum is indexed by the
original retained subsets and the actual colours at every occurrence.
The weight can be the product of one absolute marked row and the distinct
ordinary-site coefficients. The empty retained set is included
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareDegreeBlock_eq_selectionColorSum
    {X : Type*} [Fintype X] {r m d : ℕ}
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × X → Fin m)
    (v : JetLeg × X → GeneratorSpace d)
    (weight : ((i : Fin (r + 1)) → Fin (f i) → JetLeg × X) → ℂ) :
    let I := (i : Fin (r + 1)) → Fin (f i) → JetLeg × X
    let black (l : JetLeg × X) := decide (l.1.1.val % 2 = 0)
    let slot := jetKernelOneStepInputEnum f
    let coord (z : I) j := z (slot.symm j).1 (slot.symm j).2
    let color (z : I) i j := black (z i j)
    (∑ z : I, weight z •
      (let words := fun i => List.ofFn (z i)
       let lab := firstTreeInputSlotLabel words
       finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
         (idx ∘ lab) (idx ∘ lab) (v ∘ lab))) =
      ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))},
        ∑ S : JetKernelOneStepSelections f e.val,
          ∑ b : (i : Fin (r + 1)) → Fin (f i) → Bool, ∑ z : I,
            if color z = b then
              let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j))
              weight z • if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
                finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h
                  (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
              else 0
            else 0 := by
  intro I black slot coord color
  let choice (S : (i : Fin (r + 1)) → Finset (Fin (f i))) (z : I) :=
    let role := firstTreeChoiceRole (black ∘ coord z)
      ((Finset.univ.sigma S).map slot.toEmbedding)ᶜ
    weight z • if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h
        (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
    else 0
  have hword (z : I) :
      (let words := fun i => List.ofFn (z i)
       let lab := firstTreeInputSlotLabel words
       weight z • finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
         (idx ∘ lab) (idx ∘ lab) (v ∘ lab)) =
      ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))}, ∑ S : JetKernelOneStepSelections f e.val, choice (fun i => (S i).val) z := by
    dsimp only
    rw [finiteVolumeBBFWordPolynomial_ofFn C f hf z black idx idx v]
    change weight z • finiteVolumeBBFWordPolynomial C (jetKernelOneStepInputFamily f)
      (black ∘ coord z) (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z) = _
    rw [finiteVolumeBBFWordPolynomial_eq_retained_sum C _ f slot, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.smul_sum
  calc
    _ = ∑ z, ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))}, ∑ S : JetKernelOneStepSelections f e.val, choice (fun i => (S i).val) z :=
      Finset.sum_congr rfl fun z _ => hword z
    _ = ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))}, ∑ S : JetKernelOneStepSelections f e.val,
          ∑ b, ∑ z, if color z = b then choice (fun i => (S i).val) z else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm (f := fun b z => if color z = b then choice (fun i => (S i).val) z else 0)]
      exact Finset.sum_congr rfl fun z _ => by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
      by_cases h : color z = b
      · simp only [h, ite_true, choice]
        have hrole := finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (z i j).1)
        change firstTreeChoiceRole (black ∘ coord z)
          ((Finset.univ.sigma fun i => (S i).val).map slot.toEmbedding)ᶜ = _ at hrole
        rw [hrole, finiteVolumeBBF_inputRole_eq_of_color S _ b
          (fun i j => congrFun (congrFun h i) j)]
      · simp only [h, ite_false]

end TiltedIsing.Impl.Transfer
