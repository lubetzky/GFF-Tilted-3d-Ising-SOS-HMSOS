-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageRootedLift
public import TiltedIsing.Impl.RG.FirstTreesLabelledParents
public import TiltedIsing.Impl.RG.TruncatedExpectationSigns
public import TiltedIsing.Impl.RG.FirstTreesPatchCovariance
public import TiltedIsing.Impl.RG.FirstTreesInputWords
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import Mathlib.Tactic

/-! # Joint line images and lifts of one BBF summand (step (e2c))

The finite-size comparison of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]:
"Lift the contraction tree, together with the internal connecting trees of its
endpoints, starting at a fixed root") changes variables from the images of the
lines of one BBF summand to the lifts of its inputs and outputs. The tree lines
of a summand are the edges of a Wick spanning tree `S`, listed in the order of
`S.toList`; line `l` runs from the input owning its fast black slot to the
input owning its fast white slot. The external lines run from the input owning
an external slot to the output leg it is attached to; the leg of the root output
is pinned at the origin.

* `contractionHistoryCompatible_getElem`: a compatible contraction history
  contracts, at line `l`, a black and a white occurrence whose owners are the two
  endpoints of the `l`-th tree edge.
* `firstTreeChildLineEquiv`: the tree lines are in bijection with the nonroot
  vertices (the child of the parent edge of `firstTreeLabelledParent`).
* `torusFirstStep_treeLineLiftEquiv`: for any additive group `G`, the map
  (input lifts, nonroot output lifts) ↦ (tree-line differences, external-line
  differences) is an equivalence, for arbitrary line orientations.
* `torusFirstStep_bbfLineLiftEquiv`: the same in the slot conventions of the
  projected BBF summands, with values in the mode period lattice, satisfying the
  consistency hypotheses `hγ`, `hβ` of `torusFirstStep_projectedSummand_planarLift`.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-! ### Compatible histories, line by line -/

/-- **Compatibility line by line.** The `l`-th line of a compatible history
contracts a black occurrence and a white occurrence whose owners are the two
endpoints of the `l`-th edge of the list. -/
theorem contractionHistoryCompatible_getElem {V : Type*} [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V) (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es b w h) (l : ℕ)
    (hb : l < (contractionHistoryBlack h).length) (hw : l < (contractionHistoryWhite h).length)
    (he : l < es.length) :
    s(b (contractionHistoryBlack h)[l], w (contractionHistoryWhite h)[l]) =
      s(es[l].1.1, es[l].1.2) := by
  induction es generalizing q l with
  | nil => exact absurd he (Nat.not_lt_zero _)
  | cons e es ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      obtain ⟨hij, hh⟩ := hc
      cases l with
      | zero =>
        simpa only [contractionHistoryBlack, contractionHistoryWhite, List.getElem_cons_zero]
          using hij
      | succ l =>
        have hb' : l < (contractionHistoryBlack h).length := by
          simpa [contractionHistoryBlack] using hb
        have hw' : l < (contractionHistoryWhite h).length := by
          simpa [contractionHistoryWhite] using hw
        have he' : l < es.length := by simpa using he
        have H := ih (b ∘ i.succAbove) (w ∘ j.succAbove) h hh l hb' hw' he'
        simpa only [contractionHistoryBlack, contractionHistoryWhite, List.getElem_cons_succ,
          List.getElem_map, Function.comp_apply] using H

/-- **Compatibility in the `Fin`-indexed form** used by the BBF summands. -/
theorem contractionHistoryCompatible_get {V : Type*} [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V) (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es b w h) (l : Fin es.length) :
    s(b ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l)),
      w ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l))) =
      s((es.get l).1.1, (es.get l).1.2) := by
  have H := contractionHistoryCompatible_getElem es b w h hc l.val
    (by rw [contractionHistoryBlack_length]; exact l.isLt)
    (by rw [contractionHistoryWhite_length]; exact l.isLt) l.isLt
  simpa only [List.get_eq_getElem, Fin.val_cast] using H

/-! ### Tree lines and children -/

variable {r : ℕ}

/-- The parent edge of every child occurs in the edge list of the tree. -/
theorem firstTreeLabelledParent_mem_toList (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) (i : Fin r) :
    ∃ l : Fin S.toList.length, s((S.toList.get l).1.1, (S.toList.get l).1.2) =
      s(i.succ, firstTreeLabelledParent ⟨S, hS⟩ i) := by
  have hadj := (firstTreeLabelledParent_spec ⟨S, hS⟩ i).1
  have hmem : s(i.succ, firstTreeLabelledParent ⟨S, hS⟩ i) ∈ (firstTreeWickGraph S).edgeSet :=
    (SimpleGraph.mem_edgeSet _).mpr hadj
  unfold firstTreeWickGraph forestEdgeSetGraph at hmem
  rw [forestHistoryGraph_edgeSet] at hmem
  simp only [SimpleGraph.edgeSet_bot, Set.empty_union, Set.mem_ofPred_eq] at hmem
  obtain ⟨e, he, hz⟩ := hmem
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp he
  exact ⟨l, by rw [hl]; exact hz.symm⟩

/-- The tree line of the parent edge of a child. -/
@[expose] noncomputable def firstTreeChildLine (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) (i : Fin r) : Fin S.toList.length :=
  (firstTreeLabelledParent_mem_toList S hS i).choose

theorem firstTreeChildLine_spec (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) (i : Fin r) :
    s((S.toList.get (firstTreeChildLine S hS i)).1.1,
        (S.toList.get (firstTreeChildLine S hS i)).1.2) =
      s(i.succ, firstTreeLabelledParent ⟨S, hS⟩ i) :=
  (firstTreeLabelledParent_mem_toList S hS i).choose_spec

theorem firstTreeChildLine_injective (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) :
    Function.Injective (firstTreeChildLine S hS) := by
  intro i j h
  have hi := firstTreeChildLine_spec S hS i
  have hj := firstTreeChildLine_spec S hS j
  rw [h] at hi
  exact firstTreeLabelledParent_edge_injective ⟨S, hS⟩ (hi.symm.trans hj)

/-- A spanning tree on `r + 1` vertices has `r` lines. -/
theorem wickSpanningTrees_toList_length (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) : S.toList.length = r := by
  have h := wickSpanningTrees_card hS
  rw [Fintype.card_fin] at h
  rw [Finset.length_toList]
  omega

/-- **Tree lines are children.** The line of the parent edge of a child is a
bijection from the nonroot vertices to the tree lines. -/
@[expose] noncomputable def firstTreeChildLineEquiv (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) : Fin r ≃ Fin S.toList.length :=
  Equiv.ofBijective (firstTreeChildLine S hS)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨firstTreeChildLine_injective S hS, by
        rw [Fintype.card_fin, Fintype.card_fin, wickSpanningTrees_toList_length S hS]⟩)

theorem firstTreeChildLineEquiv_apply (S : Finset (ForestPair (Fin (r + 1))))
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1))) (i : Fin r) :
    firstTreeChildLineEquiv S hS i = firstTreeChildLine S hS i := rfl

/-! ### The line-lift equivalence -/

/-- **Line images and lifts (generic form).** For a Wick spanning tree `S`,
line sources `src`, external owners `own` and orientations `fwd`, the map
`(Z, δ) ↦ (l ↦ Z (src l) − Z (dst l), j ↦ ±(Z (own j) − (0, δ) j))` from input
lifts and nonroot output lifts to tree-line and external-line differences is an
equivalence (its values are given by `torusFirstStep_treeLineLiftEquiv_apply`
for any `dst` completing `src` to the edges of `S`). -/
@[expose] noncomputable def torusFirstStep_treeLineLiftEquiv {G : Type*} [AddCommGroup G] {t : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src : Fin S.toList.length → Fin (r + 1))
    (own : Fin (t + 1) → Fin (r + 1)) (fwd : Fin (t + 1) → Bool) :
    ((Fin (r + 1) → G) × (Fin t → G)) ≃ ((Fin S.toList.length → G) × (Fin (t + 1) → G)) :=
  let R := (firstTreeWick_exists_relabelling ⟨S, hS⟩).some
  let c := firstTreeChildLineEquiv S hS
  let flipT (i : Fin r) : G ≃ G := if src (c i) = i.succ then Equiv.refl G else Equiv.neg G
  let flipE (j : Fin (t + 1)) : G ≃ G := if fwd j then Equiv.neg G else Equiv.refl G
  (torusFirstStep_rootedLineLiftEquiv (G := G) R own).trans
    (((Equiv.piCongrRight flipT).trans (Equiv.arrowCongr c (Equiv.refl G))).prodCongr
      (Equiv.piCongrRight flipE))

/-- The values of the line-lift equivalence: each tree line carries the
difference of the lifts of its two endpoints (source minus target), each
external line the difference between the lift of its owner and its output leg,
in the orientation `fwd`. -/
theorem torusFirstStep_treeLineLiftEquiv_apply {G : Type*} [AddCommGroup G] {t : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (own : Fin (t + 1) → Fin (r + 1)) (fwd : Fin (t + 1) → Bool)
    (Z : Fin (r + 1) → G) (δ : Fin t → G) :
    torusFirstStep_treeLineLiftEquiv S hS src own fwd (Z, δ) =
      (fun l => Z (src l) - Z (dst l),
        fun j => if fwd j then Z (own j) - Fin.cons (α := fun _ => G) 0 δ j
          else Fin.cons (α := fun _ => G) 0 δ j - Z (own j)) := by
  let c := firstTreeChildLineEquiv S hS
  have keyT (l : Fin S.toList.length) :
      (torusFirstStep_treeLineLiftEquiv S hS src own fwd (Z, δ)).1 l =
        (if src (c (c.symm l)) = (c.symm l).succ then Equiv.refl G else Equiv.neg G)
          (Z (c.symm l).succ - Z (firstTreeLabelledParent ⟨S, hS⟩ (c.symm l))) := rfl
  have keyE (j : Fin (t + 1)) :
      (torusFirstStep_treeLineLiftEquiv S hS src own fwd (Z, δ)).2 j =
        (if fwd j then Equiv.neg G else Equiv.refl G)
          (Fin.cons (α := fun _ => G) 0 δ j - Z (own j)) := rfl
  apply Prod.ext
  · funext l
    rw [keyT]
    obtain ⟨i, rfl⟩ := c.surjective l
    rw [Equiv.symm_apply_apply]
    have hs := firstTreeChildLine_spec S hS i
    have hl := hends (c i)
    rw [firstTreeChildLineEquiv_apply] at hl ⊢
    rw [hs] at hl
    change (if src (firstTreeChildLine S hS i) = i.succ then Equiv.refl G else Equiv.neg G)
      (Z i.succ - Z (firstTreeLabelledParent ⟨S, hS⟩ i)) =
        Z (src (firstTreeChildLine S hS i)) - Z (dst (firstTreeChildLine S hS i))
    rcases Sym2.eq_iff.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, Equiv.refl_apply, h1, h2]
    · by_cases h3 : src (firstTreeChildLine S hS i) = i.succ
      · rw [ite_eq_left h3, Equiv.refl_apply]
        rw [h3] at h1
        rw [h3, ← h1, h2, h1]
      · rw [ite_eq_right h3, Equiv.neg_apply, h1, h2, neg_sub]
  · funext j
    rw [keyE]
    dsimp only
    by_cases hj : fwd j = true
    · rw [ite_eq_left hj, ite_eq_left hj, Equiv.neg_apply, neg_sub]
    · rw [ite_eq_right hj, ite_eq_right hj, Equiv.refl_apply]

/-! ### The slot conventions of the projected BBF summands -/

/-- In the patch-word occurrence family, the owner of an occurrence is the
input of its patch label. -/
theorem firstTreePatchEnum_slotIndex_fst {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)
    (s : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    (firstTreePatchEnum n (firstTreePatchSlotIndex n s)).1 =
      (firstTreeInputSlotEnum (firstTreePatchWord n) s).1 := by
  unfold firstTreePatchSlotIndex
  rw [Equiv.apply_symm_apply]
  exact firstTreePatchWord_owner n _ _ (List.get_mem _ _)

/-- **The line-lift equivalence of a BBF summand.** For the slot data of a
summand (residual slot maps `rowIx, colIx` whose inputs are the black and white
vertices of the occurrence family `a`, a history `h` compatible with the tree
`S`, external slots `slot` attached to the output legs by `σ`, with the root leg
`0`), the map from input lifts `Z` and nonroot output lifts `x` to the joint
images of the summand is an equivalence; its values are exactly the consistency
conditions `hγ`, `hβ` of `torusFirstStep_projectedSummand_planarLift` with the
output shifts `δ j = (0, x) (σ j)`. -/
theorem torusFirstStep_bbfLineLiftEquiv_exists (T : RGTorusShape) {r' : ℕ}
    (n : Fin (r' + 1) → ℕ) {q t m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r' + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin (n v))))
    (hrow : ∀ i, (firstTreePatchEnum n (rowIx i)).1 = a.blackVertex i)
    (hcol : ∀ j, (firstTreePatchEnum n (colIx j)).1 = a.whiteVertex j)
    (slot : Fin t → FirstTreePatchLabel n)
    (S : Finset (ForestPair (Fin (r' + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r' + 1)))
    (h : ContractionHistory q S.toList.length)
    (hc : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (σ : Fin t ≃ Fin (m + 2)) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    ∃ E : ((Fin (r' + 1) → Γ) × (Fin (m + 1) → Γ)) ≃
        ((Fin S.toList.length → Γm) × (Fin t → Γm)),
      ∀ Z x,
        (∀ l, (E (Z, x)).1 l = torusFirstStep_periodModeEquiv T
          (Z (firstTreePatchEnum n (rowL l)).1 - Z (firstTreePatchEnum n (colL l)).1)) ∧
        (∀ j, (E (Z, x)).2 j = torusFirstStep_periodModeEquiv T
          (if (slot j).2 then Z (slot j).1.1 - Fin.cons (α := fun _ => Γ) 0 x (σ j)
            else Fin.cons (α := fun _ => Γ) 0 x (σ j) - Z (slot j).1.1)) := by
  intro Γ Γm rowL colL
  let src (l : Fin S.toList.length) := (firstTreePatchEnum n (rowL l)).1
  let dst (l : Fin S.toList.length) := (firstTreePatchEnum n (colL l)).1
  have hends (l : Fin S.toList.length) :
      s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2) := by
    have H := contractionHistoryCompatible_get S.toList a.blackVertex a.whiteVertex h hc l
    simpa only [src, dst, rowL, colL, hrow, hcol] using H
  let own (k : Fin (m + 2)) := (slot (σ.symm k)).1.1
  let fwd (k : Fin (m + 2)) := (slot (σ.symm k)).2
  let E₀ := torusFirstStep_treeLineLiftEquiv (G := Γ) S hS src own fwd
  let M := (torusFirstStep_periodModeEquiv T).toEquiv
  let E := E₀.trans ((Equiv.arrowCongr (Equiv.refl _) M).prodCongr
    (Equiv.arrowCongr σ.symm M))
  refine ⟨E, fun Z x => ⟨fun l => ?_, fun j => ?_⟩⟩
  · change M ((E₀ (Z, x)).1 l) = _
    rw [torusFirstStep_treeLineLiftEquiv_apply S hS src dst hends own fwd Z x]
    rfl
  · change M ((E₀ (Z, x)).2 (σ.symm.symm j)) = _
    rw [torusFirstStep_treeLineLiftEquiv_apply S hS src dst hends own fwd Z x]
    simp only [Equiv.symm_symm, own, fwd, Equiv.symm_apply_apply]
    rfl

end TiltedIsing.Impl.RG

/-! ## Statements

All declarations are proof structure for the change of variables "Lift the
contraction tree, together with the internal connecting trees of its endpoints,
starting at a fixed root" of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]),
at the first integration (used by Theorem 5.15 [`thm:torus-first-step`]). None is a
source node; no premise of a source statement is involved.

* `contractionHistoryCompatible_getElem`, `contractionHistoryCompatible_get` — for a
  history compatible with the edge list `es`, the owners of the black and white
  occurrences contracted at line `l` are the endpoints of `es[l]` (as an unordered
  pair). Premise: compatibility (part of the BBF carrier
  `compatibleContractionHistories`).
* `firstTreeChildLineEquiv` — `Fin r ≃ Fin S.toList.length` sending a child to
  the line of its parent edge (`firstTreeLabelledParent`); a spanning tree on
  `r + 1` vertices has `r` lines (`wickSpanningTrees_toList_length`).
* `torusFirstStep_treeLineLiftEquiv` / `_apply` — for any additive group `G`:
  `(Fin (r+1) → G) × (Fin t → G) ≃ (Fin |S| → G) × (Fin (t+1) → G)`,
  `(Z, δ) ↦ (l ↦ Z(src l) − Z(dst l), j ↦ ±(Z(own j) − (0,δ) j))`, the external
  leg `0` pinned at `0`. Built from `torusFirstStep_rootedLineLiftEquiv` (rooted
  parent form) by reindexing lines through `firstTreeChildLineEquiv` and
  flipping orientations. Premise of `_apply`: `s(src l, dst l)` is the `l`-th
  tree edge.
* `torusFirstStep_bbfLineLiftEquiv_exists` — the projected-BBF form: values in the
  mode period lattice through `torusFirstStep_periodModeEquiv`, line `l` from the
  owner of `rowL l` to the owner of `colL l`, external slot `j` attached to leg
  `σ j` with shift `(0, x)(σ j)` (root leg `0` at the origin), orientation the
  slot colour. These are exactly `hγ`, `hβ` of
  `torusFirstStep_projectedSummand_planarLift`. Premises `hrow`, `hcol`
  (owners of the residual slot maps are the occurrence family's vertices) and
  `hc` (compatibility) hold for every summand of `torusFirstStepBBFCoordinateSum`.
-/
