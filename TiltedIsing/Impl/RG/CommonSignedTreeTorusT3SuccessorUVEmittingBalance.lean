-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
import Mathlib.Tactic

/-! # Colour balance of the emitting word of a native history

Every input pattern of a native history is a finite set of edges, and each edge contributes one
occurrence of colour tag `0` and one of colour tag `1` to its word. The fast choice `S` of a
history is balanced: it keeps as many occurrences of tag `1` (black) as of tag `0` (white).
Hence the complementary emitting word has as many occurrences of tag `0` as of tag `1`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

/-- The number of the three role fibres of a fast choice, as cardinalities of filters. -/
private theorem uvRole_black_count {N : ℕ} (col : Fin N → Bool) (S : Finset (Fin N)) :
    firstTreeRoleCount (firstTreeChoiceRole col S) .fastBlack =
      (Finset.univ.filter fun i => i ∈ S ∧ col i = true).card := by
  unfold firstTreeRoleCount
  rw [Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold firstTreeChoiceRole
  by_cases hi : i ∈ S <;> by_cases hc : col i = true <;> simp [hi, hc]

private theorem uvRole_white_count {N : ℕ} (col : Fin N → Bool) (S : Finset (Fin N)) :
    firstTreeRoleCount (firstTreeChoiceRole col S) .fastWhite =
      (Finset.univ.filter fun i => i ∈ S ∧ col i = false).card := by
  unfold firstTreeRoleCount
  rw [Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold firstTreeChoiceRole
  by_cases hi : i ∈ S <;> by_cases hc : col i = true <;> simp [hi, hc]

private theorem uvRole_external_fibre {N : ℕ} (col : Fin N → Bool) (S : Finset (Fin N)) (i : Fin N) :
    firstTreeChoiceRole col S i = .external ↔ i ∉ S := by
  unfold firstTreeChoiceRole
  by_cases hi : i ∈ S <;> by_cases hc : col i = true <;> simp [hi, hc]

/-- The external block of the canonical enumeration is a bijection onto the external fibre. -/
private theorem uvRoleExternalSlot_bijective {N : ℕ} (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) :
    Function.Bijective (fun i : Fin (firstTreeRoleCount role .external) =>
      (⟨firstTreeRoleExternalSlot role h i, firstTreeBalancedRoleEnum_external role h i⟩ :
        {j : Fin N // role j = .external})) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij => ?_, by rw [Fintype.card_fin]; rfl⟩
  have hv : firstTreeRoleExternalSlot role h i = firstTreeRoleExternalSlot role h j :=
    congrArg Subtype.val hij
  have he := congrArg Fin.val ((firstTreeBalancedRoleEnum role h).injective hv)
  apply Fin.ext
  simpa only [Fin.val_natAdd, Nat.add_left_cancel_iff] using he

/-- Counting the two colours on the external block of a balanced fast choice. -/
theorem uvExternalBlock_colour_card_eq {N : ℕ} (col : Fin N → Bool) (S : Finset (Fin N))
    (h : firstTreeRoleCount (firstTreeChoiceRole col S) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole col S) .fastBlack)
    (htot : (Finset.univ.filter fun j => col j = true).card =
      (Finset.univ.filter fun j => col j = false).card) :
    (Finset.univ.filter fun i : Fin (firstTreeRoleCount (firstTreeChoiceRole col S) .external) =>
      col (firstTreeRoleExternalSlot (firstTreeChoiceRole col S) h i) = true).card =
    (Finset.univ.filter fun i : Fin (firstTreeRoleCount (firstTreeChoiceRole col S) .external) =>
      col (firstTreeRoleExternalSlot (firstTreeChoiceRole col S) h i) = false).card := by
  set role := firstTreeChoiceRole col S with hrole
  have hbij := uvRoleExternalSlot_bijective role h
  let e := Equiv.ofBijective _ hbij
  have hcard (c : Bool) :
      (Finset.univ.filter fun i : Fin (firstTreeRoleCount role .external) =>
        col (firstTreeRoleExternalSlot role h i) = c).card =
      (Finset.univ.filter fun j : Fin N => j ∉ S ∧ col j = c).card := by
    have : (Finset.univ.filter fun i : Fin (firstTreeRoleCount role .external) =>
        col (firstTreeRoleExternalSlot role h i) = c).card =
        (Finset.univ.filter fun x : {j : Fin N // role j = .external} => col x.val = c).card := by
      apply Finset.card_bij (fun i _ => e i)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i _ j _ hij
        exact e.injective hij
      · intro x hx
        obtain ⟨i, rfl⟩ := e.surjective x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [this, ← Fintype.card_subtype, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, (uvRole_external_fibre col S x.1.1).mp x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, (uvRole_external_fibre col S y.1).mpr y.2.1⟩, y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [hcard true, hcard false]
  have hb := uvRole_black_count col S
  have hw := uvRole_white_count col S
  rw [hb, hw] at h
  have hsplit (c : Bool) :
      (Finset.univ.filter fun j : Fin N => col j = c).card =
        (Finset.univ.filter fun j : Fin N => j ∈ S ∧ col j = c).card +
        (Finset.univ.filter fun j : Fin N => j ∉ S ∧ col j = c).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      by_cases hj : j ∈ S <;> simp [hj]
    · rw [Finset.disjoint_filter]
      intro j _ hj hj'
      exact hj'.1 hj.1
  have h1 := hsplit true
  have h2 := hsplit false
  omega

/-- The number of occurrences of a colour tag in the word of a flat map of edge words. -/
private theorem uvWordCount_flatMap {α β : Type*} (es : List α) (w : α → List β) (g : β → ℕ)
    (hw : ∀ a, ((w a).map g).sum = 1) :
    (((es.flatMap w).map g).sum = es.length) := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, hw, ih, List.length_cons]
    omega

private theorem uvFin_sum_get {β : Type*} (l : List β) (f : β → ℕ) :
    (∑ j : Fin l.length, f (l.get j)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show ∑ j : Fin (l.length + 1), f ((a :: l).get j) = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.map_cons, List.sum_cons]
    congr 1

/-- The indicator that the colour tag of an occurrence is black (`c = true`, tag `≠ 0`) or white
(`c = false`, tag `0`). -/
@[expose] def uvTagIndicator {X : Type*} (c : Bool) (x : X × Fin 2) : ℕ :=
  if (x.2 != 0) = c then 1 else 0

/-- Colour counts of the slot carrier of a family of words in which every word has as many
occurrences of tag `0` as of the other tag. -/
theorem uvInputWords_colour_card_eq {V X : Type*} [Fintype V] [LinearOrder V]
    (words : V → List (X × Fin 2))
    (hbal : ∀ v, ((words v).map (uvTagIndicator true)).sum =
      ((words v).map (uvTagIndicator false)).sum) :
    (Finset.univ.filter fun j : Fin (Fintype.card (FirstTreeInputSlot words)) =>
        ((firstTreeInputSlotLabel words j).2 != 0) = true).card =
      (Finset.univ.filter fun j : Fin (Fintype.card (FirstTreeInputSlot words)) =>
        ((firstTreeInputSlotLabel words j).2 != 0) = false).card := by
  have key (c : Bool) :
      (Finset.univ.filter fun j : Fin (Fintype.card (FirstTreeInputSlot words)) =>
        ((firstTreeInputSlotLabel words j).2 != 0) = c).card =
      ∑ v, ((words v).map (uvTagIndicator c)).sum := by
    rw [Finset.card_filter]
    have h1 : (∑ j : Fin (Fintype.card (FirstTreeInputSlot words)),
        if ((firstTreeInputSlotLabel words j).2 != 0) = c then 1 else 0) =
        ∑ s : FirstTreeInputSlot words, uvTagIndicator c ((words s.1).get s.2) :=
      (firstTreeInputSlotEnum words).sum_comp
        (fun s : FirstTreeInputSlot words => uvTagIndicator c ((words s.1).get s.2))
    rw [h1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact uvFin_sum_get (words v) (uvTagIndicator c)
  rw [key true, key false]
  exact Finset.sum_congr rfl fun v _ => hbal v

/-- The word of a torus pattern has as many occurrences of tag `0` as of tag `1`. -/
theorem uvPatternWord_colour_balanced {T : RGTorusShape} (P : RGTorusPattern T) :
    ((torusFirstTreesPatternWord P).map (uvTagIndicator true)).sum =
      ((torusFirstTreesPatternWord P).map (uvTagIndicator false)).sum := by
  have hw (c : Bool) : ∀ e : RGTorusEdgeOrbit T,
      ((torusFirstTreesPatternEdgeWord e).map (uvTagIndicator c)).sum = 1 := by
    intro e
    cases c <;> simp [torusFirstTreesPatternEdgeWord, uvTagIndicator]
  unfold torusFirstTreesPatternWord
  rw [uvWordCount_flatMap _ _ _ (hw true), uvWordCount_flatMap _ _ _ (hw false)]

/-- The emitting word of every native history has as many occurrences of colour tag `0` as of
colour tag `1`. -/
theorem uvEmittingLabel_colour_card_eq {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    {k n : ℕ} (h : PhysicalTorusOuterHistory J k n) :
    (Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
      (physicalT3OuterEmittingLabel h i).2 = 0).card =
    (Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
      (physicalT3OuterEmittingLabel h i).2 = 1).card := by
  let words := physicalTorusOuterWords h.1
  have htot := uvInputWords_colour_card_eq words fun v =>
    uvPatternWord_colour_balanced (torusFirstTreesInputPattern (h.1 v))
  have hmain := uvExternalBlock_colour_card_eq
    (fun j => (firstTreeInputSlotLabel words j).2 != 0) h.2.1.val h.2.1.property htot
  have hfin (x : Fin 2) : (x = 0 ↔ (x != 0) = false) ∧ (x = 1 ↔ (x != 0) = true) := by
    revert x; decide
  have e0 : (Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
      (physicalT3OuterEmittingLabel h i).2 = 0) =
      Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
        ((firstTreeInputSlotLabel words (firstTreeRoleExternalSlot (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel words j).2 != 0) h.2.1.val) h.2.1.property i)).2 != 0)
          = false :=
    Finset.filter_congr fun i _ => (hfin _).1
  have e1 : (Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
      (physicalT3OuterEmittingLabel h i).2 = 1) =
      Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
        ((firstTreeInputSlotLabel words (firstTreeRoleExternalSlot (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel words j).2 != 0) h.2.1.val) h.2.1.property i)).2 != 0)
          = true :=
    Finset.filter_congr fun i _ => (hfin _).2
  rw [e0, e1]
  exact hmain.symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
