-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredRemainderSeries
import Mathlib.Tactic

/-! # Exact reindexing of the active outgoing branching data -/

public section

namespace TiltedIsing.Impl.RG

/-- The canonical marked branching data that can contribute to a
positive even outgoing sector. -/
abbrev SourceRGRawActiveOutgoingDatum :=
  {v : Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2) //
    Even v.2.1.external ∧ 2 ≤ v.2.1.external ∧ v.1 + 1 ≤ v.2.1.pairs}

/-- The corresponding complete-degree form indexed by retained
selections and ordered color fibers. -/
abbrev SourceRGRawValidOutgoingDatum :=
  Σ z : {z : HmsosSampledSourceBranchIndex // ∀ i, 2 ≤ z.2.2 i ∧ Even (z.2.2 i)},
    SourceRGBilinearOutgoingSector (r := z.val.1 + 1) z.val.2.2

/-- Record the exact degree vector, marked slot, retained fields and
colors of the canonical datum (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawActiveOutgoingDatum_counted
    (v : SourceRGRawActiveOutgoingDatum) : SourceRGRawValidOutgoingDatum := by
  let r := v.val.1
  let d := v.val.2.1
  let root := v.val.2.2
  let f (i : Fin (r + 2)) := d.degree i + 2
  let z : {z : HmsosSampledSourceBranchIndex // ∀ i, 2 ≤ z.2.2 i ∧ Even (z.2.2 i)} :=
    ⟨⟨r, root, f⟩, fun i => ⟨by dsimp [f]; omega, d.even i⟩⟩
  have hret := d.mem_bilinearOutgoingRetained v.property.1 v.property.2.1 v.property.2.2
  let q : SourceRGBilinearOutgoingSector (r := r + 1) f :=
    ⟨⟨d.retained, hret⟩, d.selection, ⟨d.color, d.balanced, d.nonconstant, d.even⟩⟩
  exact ⟨z, q⟩

/-- Recover the canonical marked datum at a valid complete degree.
The retained-occurrence proof already provides the positive even
degree and the number of pairs needed for a spanning tree. -/
@[expose] noncomputable def sourceRGRawValidOutgoingDatum_canonical
    (v : SourceRGRawValidOutgoingDatum) : SourceRGRawActiveOutgoingDatum := by
  let z := v.1.val
  let q := v.2
  let d := q.datum
  have he : d.external = ∑ i, q.1.val i := d.external_eq
  have hav : ∀ i, Even ((z.2.2 i - 2) + 2) := fun i =>
    (Nat.sub_add_cancel (v.1.property i).1).symm ▸ (v.1.property i).2
  have hex := (Finset.mem_filter.mp q.1.property).2
  have hpair := (sourceRGBilinearOutgoingRetained_spec hav q.1.property).2.2.2
  have hdeg := d.total_degree
  change (∑ i, (z.2.2 i - 2 + 2)) = d.pairs + d.pairs + d.external at hdeg
  change z.1 + 1 ≤ ((∑ i, (z.2.2 i - 2 + 2)) - ∑ i, q.1.val i) / 2 at hpair
  have hp : z.1 + 1 ≤ d.pairs := by rw [he] at hdeg; omega
  exact ⟨⟨z.1, d, z.2.1⟩, he.symm ▸ hex.1, he.symm ▸ hex.2.1, hp⟩

/-- Reindexing a canonical datum and returning recovers the same ordered datum. -/
theorem sourceRGRawActiveOutgoingDatum_leftInverse :
    Function.LeftInverse sourceRGRawValidOutgoingDatum_canonical sourceRGRawActiveOutgoingDatum_counted := by
  rintro ⟨⟨r, datum, root⟩, h⟩
  cases datum
  rfl

/-- Returning from a counted datum preserves its complete degree and color fiber. -/
theorem sourceRGRawActiveOutgoingDatum_rightInverse :
    Function.RightInverse sourceRGRawValidOutgoingDatum_canonical sourceRGRawActiveOutgoingDatum_counted := by
  rintro ⟨⟨⟨r, root, f⟩, hf⟩, q⟩
  obtain ⟨d, rfl⟩ : ∃ d : Fin (r + 2) → ℕ, f = fun i => d i + 2 :=
    ⟨fun i => f i - 2, funext fun i => (Nat.sub_add_cancel (hf i).1).symm⟩
  rfl

/-- The active canonical branching factors and the complete-degree
outgoing ones are indexed by equivalent data. In particular this
retains the arity and ordered Wick colors in signed sums. -/
@[expose] noncomputable def sourceRGRawActiveOutgoingDatum_equiv :
    SourceRGRawActiveOutgoingDatum ≃ SourceRGRawValidOutgoingDatum :=
  ⟨sourceRGRawActiveOutgoingDatum_counted, sourceRGRawValidOutgoingDatum_canonical,
    sourceRGRawActiveOutgoingDatum_leftInverse, sourceRGRawActiveOutgoingDatum_rightInverse⟩

end TiltedIsing.Impl.RG
