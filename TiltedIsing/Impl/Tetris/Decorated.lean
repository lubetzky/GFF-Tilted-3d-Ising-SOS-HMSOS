-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.DotArrow

/-!
# Decorated dot-and-arrow diagrams

The source definition and interface map are in §2.2 [`sec:enumeration`].
Unlike the earlier occurrence-level encoding, the carrier below stores only the dot/arrow
multiplicities and, at each corner, a finite list of blocks over the twelve local letters.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- One of the twelve indistinguishable-at-a-location letters at a corner: one dot letter for
each incident square, or either directed arrow letter for each incident edge
(Definition 2.6 [`def:decorated`]). For arrows, `backward = false` follows `cornerEdge` and
`backward = true` reverses it. -/
inductive DecoratedLetter where
  | dot (square : Fin 4)
  | arrow (edge : Fin 4) (backward : Bool)
  deriving DecidableEq, Fintype

/-- The four incident squares at `v`, listed by their lower-left lattice indices. -/
def decoratedCornerSquare (v : Square) : Fin 4 → Square := cornerSquare v

/-- The four incident edges at `v`, represented by their ordered endpoint squares. Their cyclic
list is `(v,v-e₁)`, `(v,v-e₂)`, `(v-e₁,v-e₁-e₂)`, `(v-e₂,v-e₁-e₂)`; the two arrow letters on
each edge distinguish these two endpoint orders. -/
def decoratedCornerEdge (v : Square) : Fin 4 → Square × Square := cornerEdge v

/-- The doubled vertical face-center coordinate of a dot or arrow arising at indexed level `z`.
Vertical disagreements lie at height `z+1`; horizontal disagreements lie at height `z+1/2`
(§2.2 [`sec:enumeration`]). -/
def decoratedRank : DecoratedLetter → ℤ → ℤ
  | .dot _, z => 2 * (z + 1)
  | .arrow _ _, z => 2 * z + 1

/-- The set of heights carrying one local letter. -/
def decoratedLetterLevels (σ : Cube → Bool) (v : Square) : DecoratedLetter → Set ℤ
  | .dot i => dotLevels σ (decoratedCornerSquare v i)
  | .arrow i backward =>
      let e := decoratedCornerEdge v i
      if backward then arrowLevels σ e.2 e.1 else arrowLevels σ e.1 e.2

/-- Two letters may occupy a common block precisely when they are the same letter, are dots on
different incident squares, or are arrows on different incident edges. -/
def DecoratedLettersMayTie (a b : DecoratedLetter) : Prop :=
  match a, b with
  | .dot i, .dot j => a = b ∨ i ≠ j
  | .arrow i _, .arrow j _ => a = b ∨ i ≠ j
  | .dot _, .arrow _ _ => False
  | .arrow _ _, .dot _ => False

/-- Validity of one nonempty weak-order block. Distinct letters tied together must be of the same
kind and at different locations (Definition 2.6 [`def:decorated`]). -/
def DecoratedBlockValid (b : Finset DecoratedLetter) : Prop :=
  b.Nonempty ∧ ∀ a ∈ b, ∀ c ∈ b, DecoratedLettersMayTie a c

/-- The multiplicity represented by a local letter in a dot-and-arrow diagram. -/
def decoratedMultiplicity (dot : Square → ℕ) (arr : Square → Square → ℕ)
    (v : Square) : DecoratedLetter → ℕ
  | .dot i => dot (decoratedCornerSquare v i)
  | .arrow i backward =>
      let e := decoratedCornerEdge v i
      if backward then arr e.2 e.1 else arr e.1 e.2

/-- Conditions (i) and (ii) of `def:decorated`: every block is nonempty and has only permitted
ties, and each letter occurs in as many blocks as its diagram multiplicity. -/
def DecoratedCornerOrderValid (dot : Square → ℕ) (arr : Square → Square → ℕ)
    (v : Square) (blocks : List (Finset DecoratedLetter)) : Prop :=
  (∀ b ∈ blocks, DecoratedBlockValid b) ∧
  ∀ a, blocks.countP (fun b => a ∈ b) = decoratedMultiplicity dot arr v a

/-- A decorated dot-and-arrow diagram: dot multiplicities on squares, directed arrow
multiplicities on adjacent square pairs, and at each integer-lattice corner a weak order as a
list of nonempty tied blocks (Definition 2.6 [`def:decorated`]). The incidence convention is
spelled out by `decoratedCornerSquare` and `decoratedCornerEdge`. -/
structure DecoratedDotArrow where
  dot : Square → ℕ
  arr : Square → Square → ℕ
  arr_only_on_edges : ∀ x y, arr x y ≠ 0 → SqAdj x y
  cornerOrder : ∀ _v : Square, List (Finset DecoratedLetter)
  cornerOrder_valid : ∀ v, DecoratedCornerOrderValid dot arr v (cornerOrder v)

/-- Every decorated letter's level set is finite for an admissible one-step interface. -/
theorem decoratedLetterLevels_finite (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (a : DecoratedLetter) : (decoratedLetterLevels σ v a).Finite := by
  cases a with
  | dot i =>
      exact dotLevels_finite (hσ.1 (decoratedCornerSquare v i))
  | arrow i backward =>
      let e := decoratedCornerEdge v i
      by_cases hb : backward
      · simpa [decoratedLetterLevels, hb, e] using
          arrowLevels_finite (hσ.1 e.2) (hσ.1 e.1)
      · simpa [decoratedLetterLevels, hb, e] using
          arrowLevels_finite (hσ.1 e.1) (hσ.1 e.2)

/-- The finite rank set used to construct the order at a corner. -/
noncomputable def decoratedLetterRanks (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (a : DecoratedLetter) : Finset ℤ :=
  (decoratedLetterLevels_finite σ hσ v a).toFinset.image (decoratedRank a)

/-- All ranks at which some dot or arrow occurs at `v`. -/
noncomputable def decoratedCornerRanks (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) : Finset ℤ :=
  Finset.univ.biUnion (decoratedLetterRanks σ hσ v)

/-- The block at rank `r`: exactly the local letters with an occurrence at that face-center
height. -/
noncomputable def decoratedBlockAt (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (r : ℤ) : Finset DecoratedLetter :=
  Finset.univ.filter (fun a => r ∈ decoratedLetterRanks σ hσ v a)

/-- The weak order at a corner, from lower to higher vertical face-center coordinate. -/
noncomputable def decoratedCornerOrder (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) : List (Finset DecoratedLetter) :=
  (decoratedCornerRanks σ hσ v).sort (· ≤ ·) |>.map (decoratedBlockAt σ hσ v)

private theorem decoratedLetterRanks_mem (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (a : DecoratedLetter) (r : ℤ) :
    r ∈ decoratedLetterRanks σ hσ v a ↔
      ∃ z, z ∈ decoratedLetterLevels σ v a ∧ decoratedRank a z = r := by
  simp [decoratedLetterRanks, Finset.mem_image]

private theorem decoratedCornerRanks_mem (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (r : ℤ) :
    r ∈ decoratedCornerRanks σ hσ v ↔ ∃ a, r ∈ decoratedLetterRanks σ hσ v a := by
  simp [decoratedCornerRanks]

private theorem decoratedOrder_mem (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (b : Finset DecoratedLetter) :
    b ∈ decoratedCornerOrder σ hσ v ↔
      ∃ r, r ∈ decoratedCornerRanks σ hσ v ∧ decoratedBlockAt σ hσ v r = b := by
  simp [decoratedCornerOrder, Finset.mem_sort, List.mem_map]

private theorem decoratedBlockAt_tie_valid (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (r : ℤ) {a b : DecoratedLetter}
    (ha : a ∈ decoratedBlockAt σ hσ v r) (hb : b ∈ decoratedBlockAt σ hσ v r) :
    DecoratedLettersMayTie a b := by
  have ha' : r ∈ decoratedLetterRanks σ hσ v a := (Finset.mem_filter.mp ha).2
  have hb' : r ∈ decoratedLetterRanks σ hσ v b := (Finset.mem_filter.mp hb).2
  obtain ⟨z, hz, hrz⟩ := (decoratedLetterRanks_mem σ hσ v a r).mp ha'
  obtain ⟨w, hw, hrw⟩ := (decoratedLetterRanks_mem σ hσ v b r).mp hb'
  cases a with
  | dot i =>
      cases b with
      | dot j =>
          have hzw : z = w := by simp [decoratedRank] at hrz hrw; omega
          subst w
          change DecoratedLettersMayTie (.dot i) (.dot j)
          by_cases hij : i = j
          · subst j
            left
            rfl
          · right
            exact hij
      | arrow j d =>
          simp [decoratedRank] at hrz hrw
          omega
  | arrow i d =>
      cases b with
      | dot j =>
          simp [decoratedRank] at hrz hrw
          omega
      | arrow j e =>
          have hzw : z = w := by simp [decoratedRank] at hrz hrw; omega
          subst w
          by_cases hij : i = j
          · subst j
            by_cases hde : d = e
            · subst e
              left
              rfl
            · cases d <;> cases e <;>
                simp_all [decoratedLetterLevels, arrowLevels]
          · right
            exact hij

private theorem decoratedBlockAt_valid (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) {r : ℤ} (hr : r ∈ decoratedCornerRanks σ hσ v) :
    DecoratedBlockValid (decoratedBlockAt σ hσ v r) := by
  obtain ⟨a, ha⟩ := (decoratedCornerRanks_mem σ hσ v r).mp hr
  refine ⟨⟨a, ?_⟩, ?_⟩
  · simp [decoratedBlockAt, ha]
  · intro b hb c hc
    exact decoratedBlockAt_tie_valid σ hσ v r hb hc

/-- Each letter's number of represented blocks equals the number of its levels. The doubled
height map is injective on each letter's levels. -/
private theorem decoratedLetterRanks_card (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (a : DecoratedLetter) :
    (decoratedLetterRanks σ hσ v a).card = (decoratedLetterLevels σ v a).ncard := by
  rw [decoratedLetterRanks, Finset.card_image_of_injective]
  · rw [Set.ncard_eq_toFinset_card _ (decoratedLetterLevels_finite σ hσ v a)]
  · intro z w h
    cases a <;> simp [decoratedRank] at h <;> omega

/-- The four cyclic edge pairs in the corner convention are all adjacent squares. -/
private theorem decoratedCornerEdge_adjacent (v : Square) (i : Fin 4) :
    SqAdj (decoratedCornerEdge v i).1 (decoratedCornerEdge v i).2 ∧
      SqAdj (decoratedCornerEdge v i).2 (decoratedCornerEdge v i).1 := by
  fin_cases i <;> norm_num [decoratedCornerEdge, cornerEdge, SqAdj]

/-- The arrow multiplicity function of an interface, zero away from directed edges. -/
noncomputable def interfaceArrowMultiplicity (σ : Cube → Bool) (x y : Square) : ℕ := by
  classical
  exact if SqAdj x y then arrows σ x y else 0

/-- The corner order induced by face-center heights meets both defining conditions of a
decorated diagram. -/
theorem decoratedCornerOrder_valid (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) :
    DecoratedCornerOrderValid (dots σ) (interfaceArrowMultiplicity σ) v
      (decoratedCornerOrder σ hσ v) := by
  classical
  constructor
  · intro b hb
    obtain ⟨r, hr, rfl⟩ := (decoratedOrder_mem σ hσ v b).mp hb
    exact decoratedBlockAt_valid σ hσ v hr
  · intro a
    have hperm :=
      (Finset.sort_perm_toList (decoratedCornerRanks σ hσ v) (· ≤ ·)).map
        (decoratedBlockAt σ hσ v)
    have hcount := hperm.countP_eq (fun b => a ∈ b)
    have hmap :
        (decoratedCornerOrder σ hσ v).countP (fun b => a ∈ b) =
          (decoratedCornerRanks σ hσ v).toList.countP
            (fun r => a ∈ decoratedBlockAt σ hσ v r) := by
      simpa [decoratedCornerOrder, List.countP_map, Function.comp_def] using hcount
    have hsub : decoratedLetterRanks σ hσ v a ⊆ decoratedCornerRanks σ hσ v := by
      intro r hr
      exact (decoratedCornerRanks_mem σ hσ v r).2 ⟨a, hr⟩
    have hfilter :
        (decoratedCornerRanks σ hσ v).filter
          (fun r => a ∈ decoratedBlockAt σ hσ v r) =
          decoratedLetterRanks σ hσ v a := by
      ext r
      simp only [Finset.mem_filter, decoratedBlockAt, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hr⟩
        exact hr
      · intro hr
        exact ⟨hsub hr, hr⟩
    have hcountRanks :
        (decoratedCornerRanks σ hσ v).toList.countP
            (fun r => a ∈ decoratedBlockAt σ hσ v r) =
          (decoratedLetterRanks σ hσ v a).card := by
      have hcard := (decoratedCornerRanks σ hσ v).nodup_toList.card_eq_countP
        (P := fun r => a ∈ decoratedBlockAt σ hσ v r)
      simpa [(decoratedCornerRanks σ hσ v).toList_toFinset, hfilter] using hcard.symm
    rw [hmap, hcountRanks, decoratedLetterRanks_card]
    cases a with
    | dot i =>
        simp [decoratedLetterLevels, decoratedMultiplicity, decoratedCornerSquare,
          dotLevels, dots]
    | arrow i backward =>
        have he := decoratedCornerEdge_adjacent v i
        cases backward <;>
        simp [decoratedLetterLevels, decoratedMultiplicity, interfaceArrowMultiplicity,
          he, arrows]

/-- Extends the dot-and-arrow map to the source decorated object: all multiplicities are those
of `dots` and `arrows`, while each local order is induced by vertical face-center height
(§2.2 [`sec:enumeration`]). -/
noncomputable def toDecoratedDotArrow (σ : Cube → Bool) (hσ : AdmissibleOneStep σ) :
    DecoratedDotArrow where
  dot := dots σ
  arr := interfaceArrowMultiplicity σ
  arr_only_on_edges := by
    intro x y h
    by_contra hxy
    simp [interfaceArrowMultiplicity, hxy] at h
  cornerOrder := decoratedCornerOrder σ hσ
  cornerOrder_valid := decoratedCornerOrder_valid σ hσ

/-- The list of blocks at each corner of `toDecoratedDotArrow` obeys the nonempty-block, tie,
and multiplicity conditions in `def:decorated`. -/
theorem toDecoratedDotArrow_valid (σ : Cube → Bool) (hσ : AdmissibleOneStep σ) :
    ∀ v, DecoratedCornerOrderValid (toDecoratedDotArrow σ hσ).dot
      (toDecoratedDotArrow σ hσ).arr v ((toDecoratedDotArrow σ hσ).cornerOrder v) :=
  (toDecoratedDotArrow σ hσ).cornerOrder_valid

/-- An arrow run on any edge incident to `v`, with no vertical disagreement in either incident
column between its endpoints, has a constant direction. The restriction concerns that edge and
its two endpoint squares only (§2.2 [`sec:enumeration`]). -/
theorem cornerArrowRun_constant_direction (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (i : Fin 4) (backward : Bool) (a b : ℤ)
    (hRun : a ≤ b ∧ ∀ z, a ≤ z → z < b →
      column σ (decoratedCornerEdge v i).1 z =
        column σ (decoratedCornerEdge v i).1 (z + 1) ∧
      column σ (decoratedCornerEdge v i).2 z =
        column σ (decoratedCornerEdge v i).2 (z + 1))
    (p q : ℤ) (hp : a ≤ p ∧ p ≤ b) (hq : a ≤ q ∧ q ≤ b) :
    (if backward then
      (column σ (decoratedCornerEdge v i).2 p = false ∧
        column σ (decoratedCornerEdge v i).1 p = true) ↔
      (column σ (decoratedCornerEdge v i).2 q = false ∧
        column σ (decoratedCornerEdge v i).1 q = true)
    else
      (column σ (decoratedCornerEdge v i).1 p = false ∧
        column σ (decoratedCornerEdge v i).2 p = true) ↔
      (column σ (decoratedCornerEdge v i).1 q = false ∧
        column σ (decoratedCornerEdge v i).2 q = true)) := by
  by_cases hb : backward
  · have hRunRev : a ≤ b ∧ ∀ z, a ≤ z → z < b →
        column σ (decoratedCornerEdge v i).2 z =
          column σ (decoratedCornerEdge v i).2 (z + 1) ∧
        column σ (decoratedCornerEdge v i).1 z =
          column σ (decoratedCornerEdge v i).1 (z + 1) := by
      refine ⟨hRun.1, ?_⟩
      intro z haz hzb
      exact ⟨(hRun.2 z haz hzb).2, (hRun.2 z haz hzb).1⟩
    simpa [hb] using arrowRun_constant_direction σ hσ
      (decoratedCornerEdge v i).2 (decoratedCornerEdge v i).1
      (decoratedCornerEdge_adjacent v i).2 a b hRunRev p q hp hq
  · simpa [hb] using arrowRun_constant_direction σ hσ
      (decoratedCornerEdge v i).1 (decoratedCornerEdge v i).2
      (decoratedCornerEdge_adjacent v i).1 a b hRun p q hp hq

end TiltedIsing.Impl.Tetris
