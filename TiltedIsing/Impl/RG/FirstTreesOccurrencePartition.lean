-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrenceWords
import Mathlib.Tactic

/-! # The genuine occurrence partition of a complete input family

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Occurrence labels are distinct even
when physical lattice positions coincide. The original family words
partition this occurrence carrier exactly, so independent fast/slow
choices can be transported without duplicating or dropping a slot.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Each input uses each of its occurrence labels only once. -/
theorem firstTreeOccurrenceWord_nodup (a : GaussianOccurrenceFamily V N) (i : V) :
    (a.words i).Nodup := by
  have hn := a.partition.nodup_iff.mpr (List.nodup_finRange N)
  exact (List.nodup_flatten.mp hn).1 (a.words i)
    (List.mem_map.mpr ⟨i, by simp, rfl⟩)

/-- A slot is in exactly its owner input word. No additional physical
distinctness hypothesis is involved. -/
theorem firstTreeOccurrence_mem_word_iff (a : GaussianOccurrenceFamily V N)
    (j : Fin N) (i : V) : j ∈ a.words i ↔ a.owner j = i := by
  constructor
  · exact a.support i j
  · intro hi
    have hj : j ∈ (((Finset.univ.sort (· ≤ ·)).map a.words).flatten) :=
      a.partition.mem_iff.mpr (List.mem_finRange j)
    obtain ⟨l,hl,hjl⟩ := List.mem_flatten.mp hj
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    have he := a.support v j hjl
    have hv' : v = i := he.symm.trans hi
    simpa only [hv'] using hjl

/-- The original input/position pairs biject with all occurrence slots. -/
theorem firstTreeOccurrenceSlot_bijective (a : GaussianOccurrenceFamily V N) :
    Function.Bijective (fun j : Σ i, Fin (a.words i).length => (a.words j.1).get j.2) := by
  constructor
  · intro x y hxy
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    have hi := a.support i ((a.words i).get j) (List.get_mem _ _)
    have hk := a.support k ((a.words k).get l) (List.get_mem _ _)
    have hik : i = k := hi.symm.trans ((congrArg a.owner hxy).trans hk)
    subst k
    have hjl := (firstTreeOccurrenceWord_nodup a i).injective_get hxy
    exact Sigma.ext rfl (heq_of_eq hjl)
  · intro j
    have hj := (firstTreeOccurrence_mem_word_iff a j (a.owner j)).mpr rfl
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hj
    exact ⟨⟨a.owner j,k⟩,hk⟩

/-- Actual occurrence relabelling, preserving the input and local
position of every field before any fast/external split. -/
@[expose] noncomputable def firstTreeOccurrenceSlotEquiv (a : GaussianOccurrenceFamily V N) :
    (Σ i, Fin (a.words i).length) ≃ Fin N :=
  Equiv.ofBijective _ (firstTreeOccurrenceSlot_bijective a)

end TiltedIsing.Impl.RG
