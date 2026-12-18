-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
import Mathlib.Tactic

/-! # Reindexing original occurrence slots for a chosen fast/external split

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The same complete input words are
transported by a bijection of slots. This changes neither their
generator order nor their Grassmann insertion. It allows fast black,
fast white and external slots to use the occurrence API.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}

/-- Transport the exact input-word partition to any equivalent slot
carrier, retaining the original order inside every complete vertex. -/
@[expose] noncomputable def firstTreeOccurrenceRelabel (a : GaussianOccurrenceFamily V N)
    (e : Fin M ≃ Fin N) : GaussianOccurrenceFamily V M where
  words i := (a.words i).map e.symm
  owner i := a.owner (e i)
  support i j hj := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    simpa only [Equiv.apply_symm_apply] using a.support i k hk
  partition := by
    have h := a.partition.map e.symm
    have he : (List.finRange N).map e.symm |>.Perm (List.finRange M) := by
      apply (List.perm_ext_iff_of_nodup
        ((List.nodup_finRange N).map e.symm.injective) (List.nodup_finRange M)).mpr
      intro j
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨e j,e.symm_apply_apply j⟩
    simpa only [List.map_flatten, List.map_map, Function.comp_def] using h.trans he

/-- Reindexing occurrence slots preserves every complete insertion. -/
theorem firstTreeOccurrenceRelabel_insertion (a : GaussianOccurrenceFamily V N)
    (e : Fin M ≃ Fin N) {X : Type*} [AddCommGroup X] [Module ℂ X]
    (v : Fin N → X) (i : V) :
    (firstTreeOccurrenceRelabel a e).insertion (v ∘ e) i = a.insertion v i := by
  simp only [GaussianOccurrenceFamily.insertion, firstTreeOccurrenceRelabel,
    List.map_map, Function.comp_def, Equiv.apply_symm_apply]

/-- Complete-vertex evenness is invariant under slot relabelling. -/
theorem firstTreeOccurrenceRelabel_even (a : GaussianOccurrenceFamily V N)
    (e : Fin M ≃ Fin N) (heven : ∀ i, Even (a.words i).length) :
    ∀ i, Even ((firstTreeOccurrenceRelabel a e).words i).length := by
  intro i
  simpa only [firstTreeOccurrenceRelabel, List.length_map] using heven i

end TiltedIsing.Impl.RG
