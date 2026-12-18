-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountBasic
public import TiltedIsing.Impl.Tetris.ReconstructionCorner

/-! # Corner-order encoding ingredients

The spin state in a gap is determined by the preceding dots (§2.2 [`sec:enumeration`]). These lemmas recover arrow blocks from those dot counts.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The number of dot transitions strictly below the cube level `z`
(§2.2 [`sec:enumeration`]). -/
noncomputable def dotPrefixCount (σ : Cube → Bool) (x : Square) (z : ℤ) : ℕ :=
  {t ∈ dotLevels σ x | t < z}.ncard

private theorem prefixTransitionParity (ω : ℤ → Bool) (L z : ℤ) (hLz : L ≤ z) :
    Nat.bodd ((Finset.Ico L z).filter (fun k => ω k ≠ ω (k + 1))).card =
      decide (ω L ≠ ω z) := by
  classical
  exact Int.leInduction (m := L)
    (motive := fun z _ =>
      Nat.bodd ((Finset.Ico L z).filter (fun k => ω k ≠ ω (k + 1))).card =
        decide (ω L ≠ ω z))
    (by simp)
    (by
      intro z hLz ih
      have hIco : Finset.Ico L (z + 1) = insert z (Finset.Ico L z) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      cases h0 : ω L <;> cases h1 : ω z <;> cases h2 : ω (z + 1) <;>
        simp [hIco, Finset.filter_insert, ih, h0, h1, h2]) z hLz

/-- Starting in the occupied lower tail, the column flips once at every dot. -/
theorem column_eq_not_bodd_dotPrefixCount (σ : Cube → Bool)
    (hσ : HasVerticalEnds σ) (x : Square) (z : ℤ) :
    column σ x z = !Nat.bodd (dotPrefixCount σ x z) := by
  classical
  obtain ⟨⟨L, hL⟩, _⟩ := hσ x
  let B := min (L - 1) z
  have hBz : B ≤ z := min_le_right _ _
  have hBL : B < L := by have := min_le_left (L - 1) z; omega
  have hset : {t ∈ dotLevels σ x | t < z} =
      (((Finset.Ico B z).filter (fun t => column σ x t ≠ column σ x (t + 1))) : Set ℤ) := by
    ext t
    simp only [dotLevels, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨ht, htz⟩
      refine ⟨⟨?_, htz⟩, ht⟩
      by_contra hnot
      have htL : t < L := by omega
      have htL' : t + 1 < L := by omega
      exact ht (by rw [hL t htL, hL (t + 1) htL'])
    · rintro ⟨⟨_, htz⟩, ht⟩
      exact ⟨ht, htz⟩
  have hp := prefixTransitionParity (column σ x) B z hBz
  rw [hL B hBL] at hp
  unfold dotPrefixCount
  rw [hset, Set.ncard_coe_finset]
  rw [hp]
  cases h : column σ x z <;> simp [h]

/-- The square indices at the endpoints of the four incident edges. -/
def cornerEdgeIndices : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (1, 3), (2, 3)]

private theorem cornerEdge_eq_indices (v : Square) (i : Fin 4) :
    cornerEdge v i =
      (cornerSquare v (cornerEdgeIndices i).1, cornerSquare v (cornerEdgeIndices i).2) := by
  fin_cases i <;> norm_num [cornerEdge, cornerSquare, cornerEdgeIndices]

/-- The arrow block in a gap, read solely from the numbers of preceding dots on each
of the four squares (§2.2 [`sec:enumeration`]). -/
noncomputable def arrowBlockFromDotPrefix (counts : Fin 4 → ℕ) : Finset DecoratedLetter := by
  classical
  exact Finset.univ.filter (fun a => match a with
    | .dot _ => False
    | .arrow i backward =>
      let e := cornerEdgeIndices i
      if backward then Nat.bodd (counts e.2) = true ∧ Nat.bodd (counts e.1) = false
      else Nat.bodd (counts e.1) = true ∧ Nat.bodd (counts e.2) = false)

/-- The complete arrow block is determined by the dot-prefix vector. In particular, within
a gap without dots there is no independent choice of arrow labels or ties. -/
theorem decoratedArrowBlock_eq_from_dotPrefix (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (z : ℤ) :
    decoratedBlockAt σ hσ v (2 * z + 1) =
      arrowBlockFromDotPrefix (fun i => dotPrefixCount σ (cornerSquare v i) z) := by
  classical
  ext a
  rw [mem_decoratedBlockAt_iff]
  cases a with
  | dot i =>
      simp only [decoratedLetterLevels, decoratedRank, arrowBlockFromDotPrefix,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, heq⟩
        omega
      · intro h
        exact h.elim
  | arrow i b =>
      have hend := cornerEdge_eq_indices v i
      have hcol (j : Fin 4) := column_eq_not_bodd_dotPrefixCount σ hσ.1 (cornerSquare v j) z
      cases b <;>
        simp only [decoratedLetterLevels, decoratedCornerEdge, Bool.false_eq_true,
          ↓reduceIte, decoratedRank, arrowBlockFromDotPrefix,
          Finset.mem_filter, Finset.mem_univ, true_and]
      all_goals
        have hlevel : ∀ w : ℤ, 2 * w + 1 = 2 * z + 1 ↔ w = z := by intro w; omega
        simp only [hlevel, exists_eq_right, hend, arrowLevels, Set.mem_setOf_eq]
        simp only [hcol]
        cases Nat.bodd (dotPrefixCount σ (cornerSquare v (cornerEdgeIndices i).1) z) <;>
          cases Nat.bodd (dotPrefixCount σ (cornerSquare v (cornerEdgeIndices i).2) z) <;> decide

/-- Equal dot-prefix vectors give equal arrow blocks even in different interfaces and gaps. -/
theorem decoratedArrowBlock_eq_of_dotPrefix (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v w : Square) (z t : ℤ)
    (hprefix : ∀ i : Fin 4,
      dotPrefixCount σ (cornerSquare v i) z = dotPrefixCount τ (cornerSquare w i) t) :
    decoratedBlockAt σ hσ v (2 * z + 1) = decoratedBlockAt τ hτ w (2 * t + 1) := by
  rw [decoratedArrowBlock_eq_from_dotPrefix, decoratedArrowBlock_eq_from_dotPrefix]
  congr 1
  funext i
  exact hprefix i

/-- Without a dot between two cube levels, their dot-prefix counts agree. -/
theorem dotPrefixCount_eq_of_no_dot (σ : Cube → Bool) (x : Square) (z t : ℤ)
    (hzt : z ≤ t) (hgap : ∀ r ∈ dotLevels σ x, z ≤ r → r < t → False) :
    dotPrefixCount σ x z = dotPrefixCount σ x t := by
  unfold dotPrefixCount
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, hrz⟩
    exact ⟨hr, by omega⟩
  · rintro ⟨hr, hrt⟩
    refine ⟨hr, ?_⟩
    by_contra hnot
    exact hgap r hr (by omega) hrt

/-- Arrow letters and their ties stay constant throughout any gap without dots
(§2.2 [`sec:enumeration`]). -/
theorem decoratedArrowBlock_constant_on_gap (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (z t : ℤ) (hzt : z ≤ t)
    (hgap : ∀ i : Fin 4, ∀ r ∈ dotLevels σ (cornerSquare v i), z ≤ r → r < t → False) :
    decoratedBlockAt σ hσ v (2 * z + 1) = decoratedBlockAt σ hσ v (2 * t + 1) := by
  apply decoratedArrowBlock_eq_of_dotPrefix
  intro i
  exact dotPrefixCount_eq_of_no_dot σ (cornerSquare v i) z t hzt (hgap i)

/-- No arrows occur below the first local dot. This excludes a leading arrow run from the
corner-order code (§2.2 [`sec:enumeration`]). -/
theorem decoratedArrowBlock_empty_below_dots (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (z : ℤ)
    (hbelow : ∀ i : Fin 4, ∀ r ∈ dotLevels σ (cornerSquare v i), z ≤ r) :
    decoratedBlockAt σ hσ v (2 * z + 1) = ∅ := by
  have hcount (i : Fin 4) : dotPrefixCount σ (cornerSquare v i) z = 0 := by
    have hempty : {r ∈ dotLevels σ (cornerSquare v i) | r < z} = ∅ := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hr hlt
      have := hbelow i r hr
      omega
    simp [dotPrefixCount, hempty]
  rw [decoratedArrowBlock_eq_from_dotPrefix]
  ext a
  cases a with
  | dot i => simp [arrowBlockFromDotPrefix]
  | arrow i b => cases b <;> simp [arrowBlockFromDotPrefix, hcount]

/-- The weak orders at a corner realizable by admissible interfaces with fixed local
letter multiplicities (§2.2 [`sec:enumeration`]). -/
def RealizableCornerOrders (v : Square) (multiplicity : DecoratedLetter → ℕ) :
    Set (List (Finset DecoratedLetter)) :=
  {l | ∃ (σ : Cube → Bool) (hσ : AdmissibleOneStep σ),
    (∀ a, decoratedMultiplicity (dots σ) (interfaceArrowMultiplicity σ) v a = multiplicity a) ∧
    decoratedCornerOrder σ hσ v = l}

/-- Fixed local multiplicities have only finitely many realizable weak orders. -/
theorem realizableCornerOrders_finite (v : Square) (multiplicity : DecoratedLetter → ℕ) :
    (RealizableCornerOrders v multiplicity).Finite := by
  classical
  let M := (Finset.univ : Finset DecoratedLetter).sup multiplicity
  apply (List.finite_length_le (Finset DecoratedLetter) (12 * M)).subset
  rintro l ⟨σ, hσ, hmult, rfl⟩
  calc
    (decoratedCornerOrder σ hσ v).length ≤
        ∑ a : DecoratedLetter, (decoratedLetterRanks σ hσ v a).card :=
      decoratedCornerOrder_length_le_local σ hσ v
    _ = ∑ a : DecoratedLetter, multiplicity a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [decoratedLetterRanks_card_local, hmult]
    _ ≤ ∑ _a : DecoratedLetter, M := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.le_sup ha
    _ = 12 * M := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [show Fintype.card DecoratedLetter = 12 by decide]

/-- The dot total associated with fixed corner multiplicities. -/
def cornerMultiplicityDots (multiplicity : DecoratedLetter → ℕ) : ℕ :=
  ∑ i : Fin 4, multiplicity (.dot i)

/-- The directed-arrow total associated with fixed corner multiplicities. -/
def cornerMultiplicityArrows (multiplicity : DecoratedLetter → ℕ) : ℕ :=
  ∑ i : Fin 4, (multiplicity (.arrow i false) + multiplicity (.arrow i true))

/-- The sole missing step in the corner bound is an injection into the dot-word, tie-bit,
and gap-allocation carrier. This helper records its exact counting consequence, without
claiming eq. (2.7) [`eq:dot-first`]. -/
theorem dotFirst_of_encoding (v : Square) (multiplicity : DecoratedLetter → ℕ)
    (encode : RealizableCornerOrders v multiplicity →
      CornerOrderCode (cornerMultiplicityDots multiplicity) (cornerMultiplicityArrows multiplicity))
    (hinj : Function.Injective encode) :
    (RealizableCornerOrders v multiplicity).ncard ≤
      8 ^ cornerMultiplicityDots multiplicity * Nat.choose
        (cornerMultiplicityArrows multiplicity + cornerMultiplicityDots multiplicity)
        (cornerMultiplicityDots multiplicity) := by
  classical
  letI := (realizableCornerOrders_finite v multiplicity).fintype
  have hc := Fintype.card_le_of_injective encode hinj
  rw [cornerOrderCode_card] at hc
  simpa only [Set.fintypeCard_eq_ncard] using hc

end TiltedIsing.Impl.Tetris
end
