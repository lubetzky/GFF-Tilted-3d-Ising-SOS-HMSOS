-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Wick

import Mathlib.Tactic

/-! # The telescope on a finite complete source row -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Assemble a single compatible BBF history with a finite placement
cutoff. Each source occurrence is labelled by its position in the word.
The weights are those of `markedColor` and `markedVacuum`. -/
noncomputable def item5FiniteSourceRow {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (row : (Fin e.length → Fin (s + 1)) → (Fin (q + q) → JetLeg × Pt) →
      (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  (e.length.factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin (s + 1),
    (∏ i, (((subword e f i).length.factorial : ℕ) : ℂ)) *
      jetKernelOneStepAlternating (fun β y =>
        ((s + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
          ∑ z ∈ Z, row f z β y) α x

private theorem item5_finiteSourceRow_sub {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (X Y : (Fin e.length → Fin (s + 1)) → (Fin (q + q) → JetLeg × Pt) →
      (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    item5FiniteSourceRow a Z e Y α x - item5FiniteSourceRow a Z e X α x =
      item5FiniteSourceRow a Z e (fun f z β y => Y f z β y - X f z β y) α x := by
  simp only [item5FiniteSourceRow, jetKernelOneStepAlternating, Finset.sum_sub_distrib, mul_sub]

/-- Replace the finite internal placement sum in an unmarked
`decoratedRow` by its signed telescope. The source factorial, sibling
factorial and external permutation average all precede the mark sum.
For a vacuum row the external word is empty and the same statement
applies with the vacuum input mask. -/
theorem item5_finiteSourceRow_sub_eq_telescope {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a) (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K K' : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let child (L : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
        (Fin (a.words i).length → Pt) → ℂ)
        (f : Fin e.length → Fin (s + 1)) (z : Fin (q + q) → JetLeg × Pt)
        (β : Fin n → JetLeg) (y : Fin n → Pt) (i : Fin (s + 1)) :=
      let pos := jetKernelOneStepOccurrences z β y
      L (subword e f i) i (fun k => (pos ((a.words i).get k)).1)
        (fun k => (pos ((a.words i).get k)).2)
    let eval (pair : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (L : SourceWord →
        (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
          (Fin (a.words i).length → Pt) → ℂ) :=
      item5FiniteSourceRow a Z e (fun f z β y =>
        decoratedChannel a ix.1.val ix.2.val (fun _ _ => jetKernelOneStepCovariance pair z)
          (fun _ _ => child L f z β y) .none) α x
    eval g' K' - eval g K =
      item5FiniteSourceRow a Z e (fun f z β y =>
        (a.wickSign * (contractionHistorySign ix.2.val : ℂ)) *
          (∫ u in Set.Icc (fun _ : ix.1.val => (0 : ℝ)) (fun _ => 1),
            item5WickDifference a ix u (jetKernelOneStepCovariance g z)
              (jetKernelOneStepCovariance g' z) (child K f z β y) (child K' f z β y)) *
          (monomialBasis n).coord (renormalizedExternalMonomial n)
            (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))) α x := by
  intro child eval
  unfold eval
  rw [item5_finiteSourceRow_sub]
  congr 1
  funext f z β y
  apply decoratedChannel_none_sub_eq_item5_wickDifference

end TiltedIsing.Impl.RG.Packet3
