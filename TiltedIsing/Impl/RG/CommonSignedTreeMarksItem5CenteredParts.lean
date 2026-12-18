-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegularChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChildExpansion

import Mathlib.Tactic

/-! # Local and recursive parts of a complete Wick address -/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The left summand reads an actual remainder and the right summand
reads the prescribed local contribution at the selected child occurrence. -/
abbrev Item5ChildPart := Unit ⊕ Unit

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- No additional spatial choices are made when a child is split into
its recursive and prescribed local parts. -/
noncomputable def childPart (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) (c : Item5InputComponent)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) : Item5ChildPart → ℂ
  | .inl _ =>
    let l := fun k => (z ((d.words i).get k)).1
    let x := fun k => (z ((d.words i).get k)).2
    let N := (d.words i).length
    if c = .regular ∧ mask i l then (1 + KernelChart.z H)⁻¹ ^ (N / 2) * V.remainder e N l x
    else 0
  | .inr _ => (item5CenteredChild d mask ((localState D).component H Γ e c) i z).2

/-- The part selector exhausts a child coefficient on its original
allocated word, including the empty allocation. -/
theorem sum_childPart (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) (c : Item5InputComponent)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    (∑ b, V.childPart H Γ e c d mask i z b) =
      (item5CenteredChild d mask (V.component H Γ e c) i z).2 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, childPart]
  by_cases hc : c = .regular
  · subst c
    simp only [true_and]
    exact (V.centeredChild_regular_eq_remainder_add_local H Γ e d mask i z).symm
  · rw [V.component_eq_localState_of_ne_regular H Γ e c hc]
    simp only [hc, false_and, ite_false, zero_add]

end Item5CenteredState

/-- The chronological child factor commutes with a finite refinement of
both sides, keeping the selected-child subtraction in the same part. -/
theorem item5_sum_markedChildFactor {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {h : ChannelIx a}
    (mark : Item5WickMark h) (k : Fin (r + 1))
    {I : Type*} (S : Finset I) (K K' : I → Fin (r + 1) → ℂ) :
    (∑ b ∈ S, item5MarkedChildFactor mark (K b) (K' b) k) =
      item5MarkedChildFactor mark (fun i => ∑ b ∈ S, K b i)
        (fun i => ∑ b ∈ S, K' b i) k := by
  cases mark with
  | inl i =>
    by_cases hki : k = i
    · simp only [item5MarkedChildFactor, hki, ite_true, Finset.sum_sub_distrib]
    · by_cases hlt : k < i <;> simp only [item5MarkedChildFactor, hki, hlt, ite_true, ite_false]
  | inr _ => rfl

/-- On a complete centered Wick label, every untouched sibling can
descend to its original remainder or stop at the prescribed local part.
The marked child takes the difference in the same part on both sides. -/
theorem item5_centeredAtom_eq_sum_childParts {D : KernelChart} {j r q n : ℕ}
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (words : Fin (r + 1) → SourceWord) (c : Fin (r + 1) → Item5InputComponent)
    (z : Fin (q + q + n) → JetLeg × Pt) (mark : Item5WickMark h) :
    let U i := V.component H Γ (words i) (c i)
    let U' i := W.component H' Γ' (words i) (c i)
    let L b i := V.childPart H Γ (words i) (c i) a mask i z b
    let L' b i := W.childPart H' Γ' (words i) (c i) a mask i z b
    let C := item5CenteredCovariance g (fun i => (item5CenteredChild a mask (U i) i z).1) z
    let C' := item5CenteredCovariance g' (fun i => (item5CenteredChild a mask (U' i) i z).1) z
    let wick := (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u C C' mark) *
      (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
    item5CenteredAtom a h mask g g' U U' z mark =
      ∑ p : Fin (r + 1) → Item5ChildPart,
        (∏ i, item5MarkedChildFactor mark (L (p i)) (L' (p i)) i) * wick := by
  intro U U' L L' C C' wick
  have hsum (i : Fin (r + 1)) :
      (∑ b : Item5ChildPart, item5MarkedChildFactor mark (L b) (L' b) i) =
        item5MarkedChildFactor mark
          (fun k => (item5CenteredChild a mask (U k) k z).2)
          (fun k => (item5CenteredChild a mask (U' k) k z).2) i := by
    rw [item5_sum_markedChildFactor]
    have hL : (fun k => ∑ b, L b k) = fun k => (item5CenteredChild a mask (U k) k z).2 :=
      funext fun k => V.sum_childPart H Γ (words k) (c k) a mask k z
    have hL' : (fun k => ∑ b, L' b k) = fun k => (item5CenteredChild a mask (U' k) k z).2 :=
      funext fun k => W.sum_childPart H' Γ' (words k) (c k) a mask k z
    rw [hL, hL']
  simpa only [Fintype.piFinset_univ] using
    item5_centeredAtom_eq_sum_children_of_expansions a h mask g g' U U' z mark
      (fun _ => (Finset.univ : Finset Item5ChildPart))
      (fun i b => item5MarkedChildFactor mark (L b) (L' b) i) hsum

end TiltedIsing.Impl.RG.Packet3
