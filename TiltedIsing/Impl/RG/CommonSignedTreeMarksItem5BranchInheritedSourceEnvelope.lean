-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSourceEnvelopes

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchChildRecenter

/-! # Allocated marked remainders on the actual rooted branch -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- In the branching coordinates, read each positive allocated word
at its own first source. The normalized inherited remainder carries
the same cutoff and the same segment and tag weights as the predecessor
envelope. The pair of anchors can move independently. -/
theorem item5BranchInheritedSource_env_of_occurrences {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (ζ : ℂ) {cap : ENNReal}
    (h : Env (item5RelativeOccurrenceRow A (T o) F w κ b s t) cap) :
    let slot := item5BranchChildSourceSlot a pivot owner i ho hn
    Env (fun base (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) =>
      let u := item5BranchChildSourceAnchor owner i ho z.2 base
      let query := (⟨(item5AllocationSlots owner i).map z.2, (a.words i).length,
        fun k => (z.1.val k).1, fun k => (z.1.val k).2⟩ : Item5RemainderSlot).translateSources base
      ‖ζ⁻¹ ^ (query.degree / 2)‖ₑ * ((slot z).weight κ b s t u * (A query).cutoffMass F w))
      (‖ζ⁻¹ ^ ((n + 2) / 2)‖ₑ * cap) := by
  intro slot
  obtain ⟨M, hM, hsum⟩ := item5BranchPositiveChild_env_of_occurrences a pivot owner i ho hn
    A T F w κ b s t h
  refine ⟨fun z => ‖ζ⁻¹ ^ ((n + 2) / 2)‖ₑ * M z, ?_, ?_⟩
  · intro base z
    let u := item5BranchChildSourceAnchor owner i ho z.2 base
    let e := (item5AllocationSlots owner i).map z.2
    let S : Item5RemainderSlot := ⟨e, (a.words i).length, fun k => (z.1.val k).1,
      fun k => (z.1.val k).2⟩
    let R : Item5RemainderSlot := ⟨e, n + 2, fun k => (z.1.val (Fin.cast hn.symm k)).1,
      fun k => (z.1.val (Fin.cast hn.symm k)).2⟩
    have hS : S = R := remainderSlot_cast_degree hn e _ _
    change ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
      ((slot z).weight κ b s t u * (A (S.translateSources base)).cutoffMass F w) ≤ _
    have hdeg : (‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ : ENNReal) =
        ‖ζ⁻¹ ^ ((n + 2) / 2)‖ₑ := congrArg (fun k : ℕ => ‖ζ⁻¹ ^ (k / 2)‖ₑ) hn
    rw [hS, hdeg]
    exact mul_le_mul_right (hM base z) _
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum _

/-- The relative request of the selected child is exactly the
predecessor slot read by the rooted Wick label, with its ordered
allocation including repetitions. -/
theorem item5PinnedBranchEquiv_symm_inheritedSourceSlot {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (u : Pt) (z : (k : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let e := List.ofFn p.2.val
    let f := fun j : Fin e.length => owner (Fin.cast List.length_ofFn j)
    let base := item5BranchAbsolutePivot u z x i
    let pin := item5BranchChildSourceAnchor owner i ho (z i).2 base
    (⟨subword e f i, (a.words i).length, fun k => (p.1 ((a.words i).get k)).1,
      fun k => (p.1 ((a.words i).get k)).2⟩ : Item5RemainderSlot) =
      (item5BranchChildSourceSlot a pivot owner i ho hn (z i)).atAnchor pin := by
  intro p e f base pin
  refine (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i).trans ?_
  refine Eq.trans (congrArg (fun slot : Item5RemainderSlot => slot.translateSources base) ?_)
    (item5BranchChildSourceSlot_atAnchor a pivot owner i ho hn (z i) base).symm
  exact remainderSlot_cast_degree hn ((item5AllocationSlots owner i).map (z i).2) _ _

end TiltedIsing.Impl.RG.Packet3
