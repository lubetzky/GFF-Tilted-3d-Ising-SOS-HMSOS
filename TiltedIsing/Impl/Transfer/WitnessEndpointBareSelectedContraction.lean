-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSelectionReindex
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # The selected signed rows of an inhomogeneous bare-shell datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The selected signed BBF block for separate input rows is the
contraction of those rows with their ordinary complete-word colour
masks. The distinguished root can carry the signed absolute insertion
row, while one ordinary row carries the physical chart error
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareSelectedBlock_eq_contraction
    {X : Type*} [Fintype X] {r m d : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × X → Fin m)
    (v : JetLeg × X → GeneratorSpace d)
    (R : (i : Fin (r + 1)) → (Fin (a.degree i + 2) → JetLeg × X) → ℂ) :
    let D := (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × X
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let coord (z : D) j := z (slot.symm j).1 (slot.symm j).2
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → X) :=
      if a.mask i α then R i (fun j => (α (Fin.cast (a.length i).symm j),
        x (Fin.cast (a.length i).symm j))) else 0
    (∑ z : D, if (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color then
      (∏ i, R i (z i)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
      else 0) =
      ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → X,
        jetKernelOneStepContraction a.family (fun l w => C (idx l) (idx w)) K α x •
          ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  intro D slot coord role K
  have hrow (z : D) (i : Fin (r + 1)) :
      K i (fun j => (z i (Fin.cast (a.length i) j)).1)
        (fun j => (z i (Fin.cast (a.length i) j)).2) =
      if (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i then R i (z i) else 0 := by
    dsimp only [K]
    rw [a.mask_original i (fun j => (z i j).1), jetKernelOneStepWordColorMask_iff]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  calc
    _ = ∑ z : D,
        (∏ i, K i (fun j => (z i (Fin.cast (a.length i) j)).1)
            (fun j => (z i (Fin.cast (a.length i) j)).2)) •
          finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
            role a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [hrow]
      by_cases h : (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color
      · rw [ite_eq_left h]
        apply congrArg (fun t : ℂ => t • _)
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ : ∃ i, (fun j => decide ((z i j).1.1.val % 2 = 0)) ≠ a.color i := by
          by_contra! hn
          exact h (funext hn)
        have hz : (∏ i, if (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i
            then R i (z i) else 0) = 0 :=
          Finset.prod_eq_zero (f := fun i =>
            if (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i then R i (z i) else 0)
              (Finset.mem_univ i) (ite_eq_right hi)
        rw [hz, zero_smul]
    _ = _ := a.sum_choicePolynomial_eq_contraction C idx idx v K

end TiltedIsing.Impl.Transfer
