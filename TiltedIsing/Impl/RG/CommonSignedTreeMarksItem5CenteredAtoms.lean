-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredMarkIntegral

import Mathlib.Tactic

/-! # Signed atoms of a complete centered contraction

An address retains the ordered allocation, Wick history, centered placement,
and component choices. Within that label it distinguishes one Wick mark.
The signed sine fibre belongs to the atom, rather than to the index.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The integrated contribution of one distinguished Wick occurrence
on the complete centered row. -/
noncomputable def item5CenteredAtom {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) (mark : Item5WickMark h) : ℂ :=
  let child i := item5CenteredChild a mask (U i) i z
  let child' i := item5CenteredChild a mask (U' i) i z
  let C := item5CenteredCovariance g (fun i => (child i).1) z
  let C' := item5CenteredCovariance g' (fun i => (child' i).1) z
  (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
    (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkValue a h u C C' (fun i => (child i).2) (fun i => (child' i).2) mark) *
    (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

/-- The signed row reconstructs by summing the already integrated marks. -/
theorem item5_centeredRowChange_eq_sum_atoms {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) :
    item5CenteredRowChange a h mask g g' U U' z =
      ∑ mark : Item5WickMark h, item5CenteredAtom a h mask g g' U U' z mark := by
  rw [item5_centeredRowChange_eq_sum_markIntegrals]
  simp only [item5CenteredAtom, Finset.mul_sum, Finset.sum_mul]

/-- On the common cutoff every indexed term carries the exact ordered
Taylor factor, the sibling factorial, and the Wick datum factor. -/
theorem item5_centeredContractionChange_eq_sum_atoms {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (S : SourceWord → Finset Item5InputComponent)
    (U U' : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    item5CenteredContractionChange a mask Z e g g' S U U' l x =
      ∑ owner : Fin e.length → Fin (r + 1), ∑ h : ChannelIx a, ∑ z ∈ Z,
        ∑ c ∈ Finset.univ.pi (fun i => S (subword e owner i)), ∑ mark : Item5WickMark h,
          (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
            jetKernelOneStepDatumNormalization a *
            (∏ i, ((subword e owner i).length.factorial : ℂ)) *
            item5CenteredAtom a h mask g g'
              (fun i => U (subword e owner i) i (c i (Finset.mem_univ i)))
              (fun i => U' (subword e owner i) i (c i (Finset.mem_univ i)))
              (jetKernelOneStepOccurrences z l x) mark := by
  classical
  simp only [item5CenteredContractionChange, item5_centeredRowChange_eq_sum_atoms,
    Finset.mul_sum, ← mul_assoc]

end TiltedIsing.Impl.RG.Packet3
