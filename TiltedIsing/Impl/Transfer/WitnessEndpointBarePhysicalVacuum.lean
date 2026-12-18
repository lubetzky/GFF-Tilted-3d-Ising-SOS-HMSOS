-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSelectionReindex
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import Mathlib.Tactic

/-! # The vacuum sector of the physical mixed bare-shell degree block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The scalar readout of the signed block is obtained by retaining
the empty set at every input vertex. Each surviving summand has precisely
the ordered colours and contracted occurrences of a source vacuum datum
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareDegreeBlock_scalar_eq_vacuum
    {X : Type*} [Fintype X] {r m d : ℕ}
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × X → Fin m)
    (v : JetLeg × X → GeneratorSpace d)
    (weight : ((i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × X) → ℂ) :
    let I := (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × X
    let black (l : JetLeg × X) := decide (l.1.1.val % 2 = 0)
    let P := ∑ z : I, weight z •
      (let words := fun i => List.ofFn (z i)
       let lab := firstTreeInputSlotLabel words
       finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
         (idx ∘ lab) (idx ∘ lab) (v ∘ lab))
    let slot := jetKernelOneStepInputEnum (fun i => f i + 2)
    let coord (z : I) j := z (slot.symm j).1 (slot.symm j).2
    let color (z : I) i j := black (z i j)
    let E : JetKernelOneStepSelections (fun i => f i + 2) 0 := fun _ => ⟨∅, rfl⟩
    let role (b : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) :=
      jetKernelOneStepInputRole E (fun i j => jetKernelOneStepColorRepresentative (b i j))
    grassmannScalarPart d P =
      ∑ b : {b // firstTreeRoleCount (role b) .fastWhite = firstTreeRoleCount (role b) .fastBlack},
        ∑ z : I, if color z = b.val then
          let a : SourceRGVacuumColorDatum (r + 1) :=
            ⟨Nat.succ_pos r, f, 0, E, b.val, b.property, by
              change firstTreeRoleCount (role b.val) .external = 0
              rw [jetKernelOneStepInputRole_external_count]
              simp, hf⟩
          weight z * grassmannScalarPart d
            (finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
              (role a.color) a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z))
        else 0 := by
  intro I black P slot coord color E role
  rw [show P = _ from witnessEndpoint_bareDegreeBlock_eq_selectionColorSum _ hf C idx v weight]
  simp only [map_sum]
  let F := Fintype.piFinset (fun i : Fin (r + 1) => Finset.range (f i + 2 + 1))
  let e₀ : {e // e ∈ F} := ⟨0, by simp [F, Fintype.mem_piFinset]⟩
  let B := (i : Fin (r + 1)) → Fin (f i + 2) → Bool
  let role' {e : {e // e ∈ F}} (S : JetKernelOneStepSelections (fun i => f i + 2) e.val) (b : B) :=
    jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j))
  let term {e : {e // e ∈ F}} (S : JetKernelOneStepSelections (fun i => f i + 2) e.val)
      (b : B) (z : I) : ℂ :=
    grassmannScalarPart d (if color z = b then
      weight z • if h : firstTreeRoleCount (role' S b) .fastWhite = firstTreeRoleCount (role' S b) .fastBlack then
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
          (role' S b) h (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
      else 0
    else 0)
  change (∑ e : {e // e ∈ F}, ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
      ∑ b : B, ∑ z : I, term S b z) = _
  rw [Finset.sum_eq_single e₀]
  · rw [Finset.sum_eq_single (show JetKernelOneStepSelections (fun i => f i + 2) e₀.val from E)]
    · let BT := {b : B // firstTreeRoleCount (role b) .fastWhite = firstTreeRoleCount (role b) .fastBlack}
      have hz (b : B) (hb : b ∉ (Finset.univ : Finset BT).image Subtype.val) :
          (∑ z : I, term (e := e₀) E b z) = 0 := by
        have hne : ¬ firstTreeRoleCount (role b) .fastWhite = firstTreeRoleCount (role b) .fastBlack :=
          fun h => hb (Finset.mem_image.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
        apply Finset.sum_eq_zero
        intro z _
        have he : role' (e := e₀) E b = role b := rfl
        simp only [term, he, dite_eq_right hne, smul_zero, ite_self, map_zero]
      calc
        _ = ∑ b ∈ (Finset.univ : Finset BT).image Subtype.val, ∑ z : I, term (e := e₀) E b z :=
          (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => hz b hb)).symm
        _ = ∑ b : BT, ∑ z : I, term (e := e₀) E b.val z :=
          Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro z _
          have he : role' (e := e₀) E b.val = role b.val := rfl
          by_cases hc : color z = b.val
          · simp only [term, he, hc, ite_true, dite_eq_left b.property, map_smul, smul_eq_mul]
          · simp only [term, hc, ite_false, map_zero]
    · intro S _ hS
      exfalso
      apply hS
      funext i
      exact Subtype.ext (Finset.card_eq_zero.mp (S i).property)
    · simp
  · intro e _ he
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro z _
    have hnot : firstTreeRoleCount (role' S b) .external ≠ 0 := by
      intro hz
      have hext := (jetKernelOneStepInputRole_external_count S
        (fun i j => jetKernelOneStepColorRepresentative (b i j))).symm.trans hz
      apply he
      apply Subtype.ext
      funext i
      have hi := Finset.single_le_sum (f := e.val) (fun j _ => Nat.zero_le (e.val j))
        (Finset.mem_univ i)
      change e.val i = 0
      omega
    simp only [term]
    by_cases hc : color z = b
    · rw [ite_eq_left hc]
      split_ifs with hbal
      · rw [map_smul, finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C _ _ hbal _ _ _ hnot, smul_zero]
      · rw [smul_zero, map_zero]
    · rw [ite_eq_right hc, map_zero]
  · simp

end TiltedIsing.Impl.Transfer
