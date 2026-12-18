-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesActualChoices
import Mathlib.Tactic

/-! # The occurrence carrier of actual complete input words

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Slots are input/position pairs,
even when different inputs use the same physical field. The insertion
is the original ordered exterior word, with no replacement polynomial.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

variable {V X : Type*} [Fintype V] [LinearOrder V]

/-- Finite occurrence carrier of a prescribed family of actual words. -/
abbrev FirstTreeInputSlot (words : V → List X) := Σ i : V, Fin (words i).length

/-- Enumerate the actual input/position pairs once. -/
noncomputable def firstTreeInputSlotEnum (words : V → List X) :
    Fin (Fintype.card (FirstTreeInputSlot words)) ≃ FirstTreeInputSlot words :=
  (Fintype.equivFin _).symm

/-- Ordered occurrence word belonging to one actual input. -/
noncomputable def firstTreeInputSlotWord (words : V → List X) (i : V) :
    List (Fin (Fintype.card (FirstTreeInputSlot words))) :=
  List.ofFn (fun j => (firstTreeInputSlotEnum words).symm ⟨i,j⟩)

theorem firstTreeInputSlotWord_owner (words : V → List X) (i : V)
    (j : Fin (Fintype.card (FirstTreeInputSlot words)))
    (hj : j ∈ firstTreeInputSlotWord words i) :
    (firstTreeInputSlotEnum words j).1 = i := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
  simp

theorem firstTreeInputSlotWords_partition (words : V → List X) :
    (((Finset.univ.sort (· ≤ ·)).map (firstTreeInputSlotWord words)).flatten).Perm
      (List.finRange (Fintype.card (FirstTreeInputSlot words))) := by
  have hn : (((Finset.univ.sort (· ≤ ·)).map (firstTreeInputSlotWord words)).flatten).Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      apply List.nodup_ofFn_ofInjective
      intro j k heq
      have h := (firstTreeInputSlotEnum words).symm.injective heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · rw [List.pairwise_map]
      apply (Finset.sort_nodup _ _).imp
      intro i j hij x hxi hxj
      exact hij ((firstTreeInputSlotWord_owner words i x hxi).symm.trans
        (firstTreeInputSlotWord_owner words j x hxj))
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
  intro j
  simp only [List.mem_finRange,iff_true]
  apply List.mem_flatten.mpr
  refine ⟨firstTreeInputSlotWord words (firstTreeInputSlotEnum words j).1,?_,?_⟩
  · apply List.mem_map.mpr
    exact ⟨_,by simp,rfl⟩
  · apply List.mem_ofFn.mpr
    refine ⟨(firstTreeInputSlotEnum words j).2,?_⟩
    exact (firstTreeInputSlotEnum words).symm_apply_apply j

/-- Actual complete-word family on its own occurrence carrier. -/
noncomputable def firstTreeInputWordFamily (words : V → List X) :
    GaussianOccurrenceFamily V (Fintype.card (FirstTreeInputSlot words)) where
  words := firstTreeInputSlotWord words
  owner j := (firstTreeInputSlotEnum words j).1
  support := firstTreeInputSlotWord_owner words
  partition := firstTreeInputSlotWords_partition words

/-- The physical label at an occurrence is the original input-word entry. -/
noncomputable def firstTreeInputSlotLabel (words : V → List X)
    (j : Fin (Fintype.card (FirstTreeInputSlot words))) : X :=
  (words (firstTreeInputSlotEnum words j).1).get (firstTreeInputSlotEnum words j).2

/-- The occurrence construction recovers precisely each actual original
word insertion, including its generator order and all fermionic signs. -/
theorem firstTreeInputWordFamily_insertion (words : V → List X)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : X → Y) (i : V) :
    (firstTreeInputWordFamily words).insertion (v ∘ firstTreeInputSlotLabel words) i =
      ((words i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  simp only [GaussianOccurrenceFamily.insertion,firstTreeInputWordFamily,
    firstTreeInputSlotWord,List.map_ofFn]
  congr 1
  have he : (fun j : Fin (words i).length =>
      ExteriorAlgebra.ι ℂ ((v ∘ firstTreeInputSlotLabel words)
        ((firstTreeInputSlotEnum words).symm ⟨i,j⟩))) =
      fun j => ExteriorAlgebra.ι ℂ (v ((words i).get j)) := by
    funext j
    change ExteriorAlgebra.ι ℂ (v ((fun z : FirstTreeInputSlot words =>
      (words z.1).get z.2) ((firstTreeInputSlotEnum words)
        ((firstTreeInputSlotEnum words).symm ⟨i,j⟩)))) = _
    rw [Equiv.apply_symm_apply]
  change List.ofFn (fun j : Fin (words i).length =>
    ExteriorAlgebra.ι ℂ ((v ∘ firstTreeInputSlotLabel words)
      ((firstTreeInputSlotEnum words).symm ⟨i,j⟩))) = _
  rw [he]
  change List.ofFn ((fun x => ExteriorAlgebra.ι ℂ (v x)) ∘ (words i).get) = _
  rw [← List.map_ofFn,List.ofFn_get]

/-- Actual complete-even inputs retain their evenness on the constructed
occurrence carrier; the property is not assumed of a new polynomial. -/
theorem firstTreeInputWordFamily_even (words : V → List X)
    (heven : ∀ i, Even (words i).length) :
    ∀ i, Even ((firstTreeInputWordFamily words).words i).length := by
  intro i
  simpa only [firstTreeInputWordFamily,firstTreeInputSlotWord,List.length_ofFn] using heven i

/-- Distinct occurrences of a matching word cannot share both owner and
physical label. Different input words may still use the same label. -/
theorem firstTreeInputWordFamily_position_injective (words : V → List X)
    (hnodup : ∀ i, (words i).Nodup) :
    Function.Injective (fun j =>
      ((firstTreeInputWordFamily words).owner j,firstTreeInputSlotLabel words j)) := by
  intro j k hjk
  change ((firstTreeInputSlotEnum words j).1,
    (words (firstTreeInputSlotEnum words j).1).get (firstTreeInputSlotEnum words j).2) =
    ((firstTreeInputSlotEnum words k).1,
    (words (firstTreeInputSlotEnum words k).1).get (firstTreeInputSlotEnum words k).2) at hjk
  obtain ⟨i,p,heJ⟩ := Sigma.exists.mp (Exists.intro (firstTreeInputSlotEnum words j) rfl)
  obtain ⟨l,q,heK⟩ := Sigma.exists.mp (Exists.intro (firstTreeInputSlotEnum words k) rfl)
  rw [heJ,heK] at hjk
  have hil : i = l := congrArg Prod.fst hjk
  subst l
  have hpq : p = q := (hnodup i).injective_get (congrArg Prod.snd hjk)
  apply (firstTreeInputSlotEnum words).injective
  rw [heJ,heK,hpq]

end TiltedIsing.Impl.RG
