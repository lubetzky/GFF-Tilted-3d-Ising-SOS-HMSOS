-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CofactorSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Wick
import Mathlib.Tactic

/-! # Occurrence addresses in the signed Wick difference

The mark is a child slot, a selected tree-line slot, or one signed cofactor
entry of the residual matrix. Positions and displacement choices are fixed
before forming the centered matrix. See the proof of Lemma 5.32 [`lem:marked-source-comparison`].
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The size-zero residual matrix supplies an empty cofactor index. -/
def Item5WickMark {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} (h : ChannelIx a) :=
  Fin (r + 1) ⊕ (Fin h.1.val.toList.length ⊕
    (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)))

noncomputable instance item5WickMarkFintype {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} (h : ChannelIx a) :
    Fintype (Item5WickMark h) := inferInstanceAs (Fintype (_ ⊕ (_ ⊕ (_ × _))))

/-- For a nonempty matrix use the signed minor in the original entry
position. The empty matrix has no input of this type. -/
noncomputable def item5IntegratedEntry {d : ℕ} (B B' : Matrix (Fin d) (Fin d) ℂ) :
    Fin d → Fin d → ℂ :=
  match d with
  | 0 => fun i => i.elim0
  | _ + 1 => fun i j => ∫ u in (0 : ℝ)..1,
      jetGramEntryMark (B + (u : ℂ) • (B' - B)) (B' - B) i j

/-- Sum over all actual entry pairs, including the empty residual case. -/
theorem item5_sum_integratedEntry {d : ℕ} (B B' : Matrix (Fin d) (Fin d) ℂ) :
    (∑ ij : Fin d × Fin d, item5IntegratedEntry B B' ij.1 ij.2) = B'.det - B.det := by
  cases d with
  | zero => rw [item5_det_empty_sub]; simp
  | succ d =>
    rw [Fintype.sum_prod_type, item5_det_sub_eq_sum_integrated_cofactors, Finset.sum_comm]
    rfl

/-- One signed mark at a fixed forest point. The siblings use the
prescribed old/new mixture from the ordered product telescope. -/
noncomputable def item5WickMarkValue {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ) :
    Item5WickMark h → ℂ :=
  let c := h.2.val
  let line (G : Matrix (Fin q) (Fin q) ℂ) (i : Fin h.1.val.toList.length) :=
    G (jetKernelOneStepHistoryBlackEmbedding c i) (jetKernelOneStepHistoryWhiteEmbedding c i)
  let B := wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u c
  let B' := wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C' u c
  fun mark => match mark with
    | .inl i => item5ProductMark K K' i * (∏ k, line C k) * B.det
    | .inr (.inl i) => (∏ k, K' k) * item5ProductMark (line C) (line C') i * B.det
    | .inr (.inr (i, j)) => (∏ k, K' k) * (∏ k, line C' k) * item5IntegratedEntry B B' i j

/-- The Wick difference is the sum over single marked occurrences.
This uses the signed integral, also for singular residual matrices. -/
theorem item5_sum_wickMarkValue {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ) :
    (∑ mark : Item5WickMark h, item5WickMarkValue a h u C C' K K' mark) =
      item5WickDifference a h u C C' K K' := by
  change (∑ mark : Fin (r + 1) ⊕ (Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))),
    item5WickMarkValue a h u C C' K K' mark) = _
  simp only [Fintype.sum_sum_type, item5WickMarkValue, ← Finset.sum_mul, ← Finset.mul_sum,
    item5_sum_integratedEntry]
  rw [item5WickDifference, ← item5_det_sub_eq_integral, add_assoc]

end TiltedIsing.Impl.RG.Packet3
