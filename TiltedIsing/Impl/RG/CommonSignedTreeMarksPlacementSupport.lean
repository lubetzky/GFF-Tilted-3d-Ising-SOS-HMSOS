-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksAllocationFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordMonomial
import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition

/-! # Physical support of the complete correction placement -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3 Classical
open scoped BigOperators

/-- The field and source support of one placed correction child. -/
@[expose] noncomputable def correctionChildSupport
    {r N : ℕ} (f : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → JetLeg × Pt)
    (μ : Fin r → FirstBulkSourceMultiIndex) (v : Fin r) : Finset FieldOccurrence :=
  firstBulkSourceMarkedSupport
    (Finset.univ.image fun i => (correctionSite (z ((f.words v).get i))).1) (μ v)

theorem correctionSite_mem_childSupport
    {r N : ℕ} (f : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → JetLeg × Pt)
    (μ : Fin r → FirstBulkSourceMultiIndex) (i : Fin N) :
    (correctionSite (z i)).1 ∈ correctionChildSupport f z μ (f.owner i) := by
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp
    ((firstTreeOccurrence_mem_word_iff f i (f.owner i)).mpr rfl)
  exact (mem_firstBulkSourceMarkedSupport _ _ _).mpr
    (Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [hk]⟩))

theorem correctionChildSupport_nonempty
    {r N : ℕ} (f : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → JetLeg × Pt)
    (μ : Fin r → FirstBulkSourceMultiIndex) (v : Fin r) (h : 0 < (f.words v).length) :
    (correctionChildSupport f z μ v).Nonempty := by
  let i := (f.words v).get ⟨0, h⟩
  have hi : f.owner i = v := f.support v i (List.get_mem _ _)
  exact ⟨_, hi ▸ correctionSite_mem_childSupport f z μ i⟩

private theorem allocated_count_ne_zero
    {r : ℕ} (l : SourceWord) (owner : Fin l.length → Fin r) {e : CoefficientRgEdge}
    (he : counts l.get e ≠ 0) :
    ∃ v, counts (subword l owner v).get e ≠ 0 := by
  have hmem : e ∈ l := by
    simpa only [counts, Multiset.toFinsupp_apply, List.ofFn_get, Multiset.count_ne_zero,
      Multiset.mem_coe] using he
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  refine ⟨owner i, ?_⟩
  rw [counts_subword_eq_curry]
  change _ ≠ 0
  simp only [Finsupp.curry_apply, Multiset.toFinsupp_apply, Multiset.count_ne_zero,
    Multiset.mem_coe, List.mem_ofFn]
  exact ⟨i, Prod.ext rfl hi⟩

/-- The support used the mass lies in the union of the actual child
supports. This includes vacuum rows, where every root comes from a mark. -/
theorem correctionOutputSupport_subset
    {r N n : ℕ} (f : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → JetLeg × Pt)
    (l : SourceWord) (owner : Fin l.length → Fin r) (retain : Fin n → Fin N) :
    firstBulkSourceMarkedSupport
      (Finset.univ.image fun i => (correctionSite (z (retain i))).1) (counts l.get) ⊆
        Finset.univ.biUnion
          (correctionChildSupport f z (fun v => counts (subword l owner v).get)) := by
  intro x hx
  rw [mem_firstBulkSourceMarkedSupport] at hx
  rcases hx with hs | ⟨e, he, hx⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, correctionSite_mem_childSupport _ _ _ _⟩
  · obtain ⟨v, hv⟩ := allocated_count_ne_zero l owner he
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
    exact (mem_firstBulkSourceMarkedSupport _ _ _).mpr (Or.inr ⟨e, hv, hx⟩)

end TiltedIsing.Impl.RG.P188
