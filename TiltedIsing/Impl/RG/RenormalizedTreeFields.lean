-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeContraction
import Mathlib.Tactic

/-!
# Exact transport of child fields and positions

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The field-selection data are a bijection of actual
occurrences, even when the physical positions or flavor labels repeat.
The reconstructed positions used by the amplitude agree exactly with
those supplied by each child functional.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Each complete word has distinct occurrence slots. -/
theorem GaussianOccurrenceFamily.word_nodup
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s) :
    (a.words i).Nodup := by
  have hn := a.partition.nodup_iff.mpr (List.nodup_finRange N)
  apply (List.nodup_flatten.mp hn).1
  exact List.mem_map.mpr ⟨i, by simp, rfl⟩

/-- The complete child words partition the occurrence carrier bijectively.
This is field-selection transport, with no physical injectivity assumption. -/
theorem GaussianOccurrenceFamily.word_slots_bijective
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) :
    Function.Bijective (fun p : Σ i : Fin s, Fin (a.words i).length => (a.words p.1).get p.2) := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ heq
    dsimp only at heq
    have hi := a.support i _ (List.get_mem _ k)
    have hj := a.support j _ (List.get_mem _ l)
    have hij : i = j := by rw [heq] at hi; exact hi.symm.trans hj
    subst j
    have hkl := (a.word_nodup i).injective_get heq
    cases hkl
    rfl
  · intro j
    exact ⟨⟨a.owner j, a.wordSlot j⟩, a.get_wordSlot j⟩

/-- A field-selected vertex really transports all occurrence slots. -/
@[expose] noncomputable def GaussianOccurrenceFamily.wordSlotsEquiv
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) :
    (Σ i : Fin s, Fin (a.words i).length) ≃ Fin N :=
  Equiv.ofBijective _ a.word_slots_bijective

/-- Reassembly returns each actual child position exactly, rather than a
chosen representative or a norm-bound surrogate. -/
theorem renormalizedOccurrencePositions_child
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N)
    (x : (i : Fin s) → RenormalizedPositions (a.words i).length)
    (i : Fin s) (k : Fin (a.words i).length) :
    renormalizedOccurrencePositions a x ((a.words i).get k) = x i k := by
  have hp : (⟨a.owner ((a.words i).get k), a.wordSlot ((a.words i).get k)⟩ :
      Σ j : Fin s, Fin (a.words j).length) = ⟨i, k⟩ :=
    a.word_slots_bijective.1 (a.get_wordSlot ((a.words i).get k))
  exact congrArg (fun p : Σ j : Fin s, Fin (a.words j).length => x p.1 p.2) hp

end TiltedIsing.Impl.RG
