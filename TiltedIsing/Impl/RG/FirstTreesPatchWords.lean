-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchEndpoints
public import TiltedIsing.Impl.RG.FirstTreesInputWords
import Mathlib.Tactic

/-! # Complete words for an arbitrary family of transformed fat inputs

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Each input retains its own selected
matrix, even if different inputs overlap. Slots consist of its white
rows followed by its transformed black columns. The Gaussian row/column
convention is the one in `firstTreeFastCovariance`: row generators
represent white fields, column generators represent black linear forms.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each input has its own number of dimers; no common size is imposed. -/
abbrev FirstTreePatchLabel (n : V → ℕ) := (Σ i : V, Fin (n i)) × Bool

/-- White rows followed by transformed black columns, in original order. -/
def firstTreePatchWord (n : V → ℕ) (v : V) : List (FirstTreePatchLabel n) :=
  List.ofFn (fun j : Fin (n v) => ((⟨v,j⟩ : Σ i : V, Fin (n i)),true)) ++
    List.ofFn (fun j : Fin (n v) => ((⟨v,j⟩ : Σ i : V, Fin (n i)),false))

theorem firstTreePatchWord_even (n : V → ℕ) (v : V) :
    Even (firstTreePatchWord n v).length := by
  simp only [firstTreePatchWord,List.length_append,List.length_ofFn]
  exact ⟨n v, rfl⟩

theorem firstTreePatchWord_nodup (n : V → ℕ) (v : V) :
    (firstTreePatchWord n v).Nodup := by
  rw [firstTreePatchWord,List.nodup_append]
  refine ⟨List.nodup_ofFn_ofInjective ?_,List.nodup_ofFn_ofInjective ?_,?_⟩
  · intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2
  · intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2
  · intro x hx y hy he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    have := congrArg Prod.snd he
    simp at this

theorem firstTreePatchWord_owner (n : V → ℕ) (v : V) (x : FirstTreePatchLabel n)
    (hx : x ∈ firstTreePatchWord n v) : x.1.1 = v := by
  rcases List.mem_append.mp hx with hx | hx <;>
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx <;> rfl

/-- Actual physical anchor of an input's row or column occurrence. -/
noncomputable def firstTreePatchLabelPosition {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (x : FirstTreePatchLabel n) : HexVertex :=
  if x.2 then firstTreePatchWhitePosition (S x.1.1) x.1.2
  else firstTreePatchBlackPosition (S x.1.1) x.1.2

/-- The original occurrence's label belongs to the same input. -/
theorem firstTreePatchSlotLabel_owner (n : V → ℕ)
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    (firstTreeInputSlotLabel (firstTreePatchWord n) j).1.1 =
      (firstTreeInputWordFamily (firstTreePatchWord n)).owner j := by
  apply firstTreePatchWord_owner
  exact List.get_mem _ _

/-- Every transformed endpoint is in the full actual input support. -/
theorem firstTreePatchSlotPosition_mem {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    firstTreePatchLabelPosition S (firstTreeInputSlotLabel (firstTreePatchWord n) j) ∈
      firstTreePatchSupport (S ((firstTreeInputWordFamily (firstTreePatchWord n)).owner j)) := by
  rw [← firstTreePatchSlotLabel_owner]
  unfold firstTreePatchLabelPosition
  split_ifs
  · exact firstTreePatchWhitePosition_mem _ _
  · exact firstTreePatchBlackPosition_mem _ _

/-- Within a fixed Gaussian colour, physical anchors distinguish the
original input occurrences, including all exceptional patch columns. -/
theorem firstTreePatchSlotPosition_injOn {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (colour : Bool) :
    Set.InjOn (fun j =>
      ((firstTreeInputWordFamily (firstTreePatchWord n)).owner j,
        firstTreePatchLabelPosition S (firstTreeInputSlotLabel (firstTreePatchWord n) j)))
      {j | (firstTreeInputSlotLabel (firstTreePatchWord n) j).2 = colour} := by
  intro j hj k hk he
  apply firstTreeInputWordFamily_position_injective (firstTreePatchWord n)
    (firstTreePatchWord_nodup n)
  refine Prod.ext (congrArg (fun p : V × HexVertex => p.1) he) ?_
  let x := firstTreeInputSlotLabel (firstTreePatchWord n) j
  let y := firstTreeInputSlotLabel (firstTreePatchWord n) k
  have howner : x.1.1 = y.1.1 :=
    (firstTreePatchSlotLabel_owner n j).trans
      ((congrArg Prod.fst he).trans (firstTreePatchSlotLabel_owner n k).symm)
  have hpos : firstTreePatchLabelPosition S x = firstTreePatchLabelPosition S y :=
    congrArg Prod.snd he
  have hx : x.2 = colour := hj
  have hy : y.2 = colour := hk
  change x = y
  obtain ⟨⟨v,i⟩,cx⟩ := x
  obtain ⟨⟨w,l⟩,cy⟩ := y
  dsimp only at howner hx hy hpos ⊢
  subst w
  subst cx
  subst cy
  have hil : i = l := by
    cases colour
    · apply firstTreePatchBlackPosition_injective (S v)
      simpa [firstTreePatchLabelPosition] using hpos
    · apply firstTreePatchWhitePosition_injective (S v)
      simpa [firstTreePatchLabelPosition] using hpos
  subst l
  rfl

end TiltedIsing.Impl.RG
