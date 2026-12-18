-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSourcePins
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitEnvelopeSum

/-! # Predecessor envelopes in actual branch placement coordinates -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The branch reindexing keeps each recursive occurrence at its
relative query. The induction envelope therefore pulls back on the
complete child addresses, before summing over the cutoff. -/
theorem item5BranchPositiveChild_occurrenceEnv {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) {cap : ENNReal}
    (h : Env (item5RelativeOccurrenceRow A (T o) F w κ b s t) cap) :
    let slot := item5BranchChildSourceSlot a pivot owner i ho hn
    Env (fun base (p : Σ z, (A ((slot z).atAnchor 0)).Ix) =>
      item5RelativeOccurrenceRow A (T o) F w κ b s t
        (item5BranchChildSourceAnchor owner i ho p.1.2 base) ⟨slot p.1, p.2⟩) cap := by
  intro slot
  let e (p : Σ z, (A ((slot z).atAnchor 0)).Ix) :
      Σ r : Item5RelativeSourceSlot o, (A (r.atAnchor 0)).Ix :=
    ⟨slot p.1, p.2⟩
  have he : Function.Injective e := by
    rintro ⟨z, v⟩ ⟨z', v'⟩ hp
    have hz : z = z' := item5BranchChildSourceSlot_injective a pivot owner i ho hn (congrArg Sigma.fst hp)
    subst z'
    exact congrArg (fun v => Sigma.mk z v) (eq_of_heq (Sigma.mk.inj hp).2)
  obtain ⟨B, hB, hsum⟩ := h
  exact ⟨B ∘ e, fun _ _ => hB _ _, (ENNReal.tsum_comp_le_tsum_of_injective he B).trans hsum⟩

/-- The induction envelope at the allocated order bounds this
child on the same cutoff. Its source anchor moves with its own
absolute pivot and its relative source offset. -/
theorem item5BranchPositiveChild_env_of_occurrences {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) {cap : ENNReal}
    (h : Env (item5RelativeOccurrenceRow A (T o) F w κ b s t) cap) :
    Env (fun base (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) =>
      let u := item5BranchChildSourceAnchor owner i ho z.2 base
      let v := item5BranchChildSourceSlot a pivot owner i ho hn z
      let query := (⟨(item5AllocationSlots owner i).map z.2, n + 2,
        fun k => (z.1.val (Fin.cast hn.symm k)).1,
        fun k => (z.1.val (Fin.cast hn.symm k)).2⟩ : Item5RemainderSlot).translateSources base
      v.weight κ b s t u * (A query).cutoffMass F w) cap := by
  obtain ⟨B, hB, hsum⟩ := item5RelativeCutoffMass_env_of_occurrences A T F w κ b s t h
  let slot := item5BranchChildSourceSlot a pivot owner i ho hn
  refine ⟨B ∘ slot, ?_, (ENNReal.tsum_comp_le_tsum_of_injective
    (item5BranchChildSourceSlot_injective a pivot owner i ho hn) B).trans hsum⟩
  intro base z
  dsimp only [Function.comp_apply]
  rw [← item5BranchChildSourceSlot_atAnchor a pivot owner i ho hn z base]
  exact hB _ (slot z)

end TiltedIsing.Impl.RG.Packet3
