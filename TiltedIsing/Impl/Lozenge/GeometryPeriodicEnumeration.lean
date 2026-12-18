-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicSupportCount
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPatternFiber
public import TiltedIsing.Impl.Lozenge.GeometryEnumeration

/-!
# Periodic geometric patterns and their matching codes

Actual quotient lozenge patterns in Lemma 3.9 [`lem:periodic-unions`]. Presentations are
existential witnesses and are never counted with multiplicity.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Edges of a specified lozenge orientation on the existing quotient
honeycomb (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def periodicOrientationGraph (L : AddSubgroup HexCoord) (o : Fin 3) :
    SimpleGraph (QuotientHexVertex L) where
  Adj v w := w = quotientNeighbor L v o
  symm := ⟨by intro v w h; rw [h]; exact (quotientNeighbor_involutive L o v).symm⟩
  loopless := ⟨by intro v h; exact (quotientHoneycomb L).loopless.1 v ⟨o, h⟩⟩

/-- Count distinct quotient lozenges of the specified orientation,
including on noncontractible class supports (§3.1.2 [`sec:fattening`]). -/
def periodicOrientedTiles {L : AddSubgroup HexCoord} (o : Fin 3)
    (P : Finset (Sym2 (QuotientHexVertex L))) :=
  P.filter (· ∈ (periodicOrientationGraph L o).edgeSet)

/-- Forgetting support subtypes loses no exceptional matching edge. Each
such edge is one of the oriented lozenges of the original pattern. -/
theorem periodicPattern_exceptional_card_le (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (P : PeriodicPatternOnSupport V) :
    (matchingExceptionalSelection (periodicExceptionalCandidates n Θ₁ Θ₂ o V)
      (periodicPatternMatching P)).card ≤ (periodicOrientedTiles o P.val).card := by
  classical
  apply Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
  · intro e he
    induction e using Sym2.ind with
    | _ v w =>
      obtain ⟨hc, hp⟩ := Finset.mem_filter.mp he
      have hp' : s(v.val, w.val) ∈ P.val := hp
      have hn : ¬ (periodicRemainingGraph n Θ₁ Θ₂ o V).Adj v w := by
        have hh := (Finset.mem_sdiff.mp hc).2
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hh
      have ha := P.property.1.1 _ hp'
      obtain ⟨i, hi⟩ := ha
      have hio : i = o := by
        by_contra h
        exact hn ⟨i, h, hi⟩
      exact Finset.mem_filter.mpr ⟨hp', by
        change w.val = quotientNeighbor _ v.val o
        simpa [hio] using hi⟩
  · intro e _ f _ h
    exact Sym2.map.injective Subtype.val_injective h

/-- The single tagged exceptional set is the disjoint sum of the six
extracted exceptional sets (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicExceptionalSelection_card (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (M : PeriodicSixSupportMatchings n Θ₁ Θ₂ S) :
    (periodicExceptionalSelection n Θ₁ Θ₂ o S M).card =
      ∑ i, (matchingExceptionalSelection
        (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)) (M i)).card := by
  classical
  have heq : periodicExceptionalSelection n Θ₁ Θ₂ o S M =
      Finset.univ.sigma (fun i => Finset.univ.filter
        fun e : periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i) =>
          e.val ∈ (M i).val.edgeSet) := by
    ext e
    simp [periodicExceptionalSelection]
  rw [heq, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [matchingExceptionalSelection]
  have he : (Finset.univ.filter
      (fun e : periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i) =>
        e.val ∈ (M i).val.edgeSet)) =
      ((periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)).filter
        (fun e => e ∈ (M i).val.edgeSet)).subtype
          (· ∈ periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)) := by
    ext e
    simp
  rw [he, Finset.card_subtype]
  congr 1
  ext e
  simp [and_comm]

/-- A source presentation of the periodic class-union family, Lemma 3.9 [`lem:periodic-unions`]. Supports already carry the tiling, closure, connectivity,
size and root conditions; here we retain the actual class patterns and
source orientation budget as well. -/
structure PeriodicSixUnionPresentation (n Θ₁ Θ₂ : ℕ+) (R δ κ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) where
  tiles : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
  classes : Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
  remainder : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
  orientations : Fin 6 → Fin 3
  matching : TorusPatterns.IsLozengeMatching tiles
  size_eq : tiles.card = s
  union_eq : tiles = (Finset.univ.biUnion classes) ∪ remainder
  tiling : Set (HexVertex × HexVertex)
  perfect : IsPerfectHoneycombMatching tiling
  periodic : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)
  agreement : ∀ e ∈ tiling, periodic.val e.1 = edgeOrientation e.1 e.2
  centers : Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂)
  subset_tiling : ∀ e ∈ tiles, ∃ a ∈ tiling,
    Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(a.1, a.2) = e
  connected : ((honeycombTorus n Θ₁ Θ₂).induce
    (TorusPatterns.lozengePatternSupport tiles : Set _)).Connected
  rooted : root ∈ TorusPatterns.lozengePatternSupport tiles
  closure_eq : ∀ i, TorusPatterns.lozengePatternSupport (classes i) =
    quotientTilingClosureSupport n Θ₁ Θ₂ tiling
      (flatTorusBallUnion n Θ₁ Θ₂ (centers i : Set _) R)
  remainder_le : (remainder.card : ℝ) ≤ δ * s
  exceptional_le : (∑ i, ((periodicOrientedTiles (orientations i) (classes i)).card : ℝ)) ≤ κ * s


/-- The geometric presentation supplies the exact support-family witness. -/
theorem PeriodicSixUnionPresentation.supports_mem {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    IsPeriodicSixUnionSupportTuple n Θ₁ Θ₂ R δ s root
      (periodicSixUnionSupports p.classes p.remainder) :=
  ⟨p.tiling, p.perfect, p.periodic, p.agreement, p.centers,
    p.tiles, p.remainder, p.classes, p.matching, p.size_eq,
    p.subset_tiling, p.union_eq, p.connected, p.rooted, p.closure_eq,
    p.remainder_le, rfl⟩

/-- Every class and the remainder is a subpattern of the source pattern. -/
theorem PeriodicSixUnionPresentation.subsets {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (∀ i, p.classes i ⊆ p.tiles) ∧ p.remainder ⊆ p.tiles := by
  constructor
  · intro i e he
    rw [p.union_eq]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  · rw [p.union_eq]
    exact Finset.subset_union_right

/-- The six actual supported class matchings. -/
def PeriodicSixUnionPresentation.classMatchings {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    PeriodicSixSupportMatchings n Θ₁ Θ₂
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i)) :=
  fun i => periodicPatternMatching ⟨p.classes i,
    periodicLozengeMatching_mono (p.subsets.1 i) p.matching, rfl⟩

/-- The source orientation budget bounds the extracted tagged set; no
matching-fiber estimate is taken as an additional hypothesis. -/
theorem PeriodicSixUnionPresentation.exceptional_budget {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (periodicExceptionalSelection n Θ₁ Θ₂ p.orientations
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i)) p.classMatchings).card ≤
        ⌊κ * s⌋₊ := by
  apply Nat.le_floor
  apply le_trans _ p.exceptional_le
  rw [periodicExceptionalSelection_card, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast periodicPattern_exceptional_card_le n Θ₁ Θ₂ (p.orientations i) _
    ⟨p.classes i, periodicLozengeMatching_mono (p.subsets.1 i) p.matching, rfl⟩

/-- Actual source patterns rooted at the specified elementary triangle
(Lemma 3.9 [`lem:periodic-unions`]). Presentations are existential, not counted. -/
def periodicSixUnionPatterns (n Θ₁ Θ₂ : ℕ+) (R δ κ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {W // ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root, p.tiles = W}

/-- Support tuples with the two size budgets needed by matching enumeration.
Both budgets are derived from a geometric presentation below. -/
abbrev PeriodicBudgetedSupports (n Θ₁ Θ₂ : ℕ+) (R δ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {V : periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root //
    (∑ i : Fin 6, ((V.val i.castSucc).card : ℝ)) ≤ 12 * s ∧
      ((V.val 6).card : ℝ) ≤ 2 * δ * s}

/-- Six supported matchings and the unrestricted remainder on the seventh
support (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
abbrev PeriodicCombinedCodes (n Θ₁ Θ₂ : ℕ+) (R δ κ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  Σ V : PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root,
    Σ o : Fin 6 → Fin 3,
      PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o (fun i => V.val.val i.castSucc) ⌊κ * s⌋₊ ×
        PeriodicSupportMatching (V.val.val 6)

/-- Decode the union, forgetting all witnesses and class overlaps. -/
def periodicCombinedDecode {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (c : PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) :=
  (Finset.univ.biUnion fun i => periodicMatchingPattern (c.2.2.1.val i)) ∪
    periodicMatchingPattern c.2.2.2

/-- All seven exact support budgets follow from the source tile bounds. -/
theorem PeriodicSixUnionPresentation.support_budgets {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (∑ i : Fin 6, ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ)) ≤ 12 * s ∧
      ((TorusPatterns.lozengePatternSupport p.remainder).card : ℝ) ≤ 2 * δ * s := by
  constructor
  · have h (i : Fin 6) : ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ) ≤
        2 * s := by
      rw [TorusPatterns.lozengePatternSupport_card _
        (periodicLozengeMatching_mono (p.subsets.1 i) p.matching)]
      have h := Finset.card_le_card (p.subsets.1 i)
      rw [p.size_eq] at h
      exact_mod_cast Nat.mul_le_mul_left 2 h
    change (∑ i : Fin 6, ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ)) ≤ 12 * s
    calc
      _ ≤ ∑ _i : Fin 6, 2 * (s : ℝ) := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp; ring
  · change ((TorusPatterns.lozengePatternSupport p.remainder).card : ℝ) ≤ _
    rw [TorusPatterns.lozengePatternSupport_card _
      (periodicLozengeMatching_mono p.subsets.2 p.matching)]
    push_cast
    linarith [p.remainder_le]

/-- The exact seven source supports, with their derived size bounds. -/
def PeriodicSixUnionPresentation.budgetedSupports {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root :=
  ⟨⟨periodicSixUnionSupports p.classes p.remainder, p.supports_mem⟩, by
    simpa only [periodicSixUnionSupports, Fin.lastCases_castSucc, show (6 : Fin 7) = Fin.last 6 by decide,
      Fin.lastCases_last]
      using p.support_budgets⟩

/-- Transport a supported matching without changing any lozenge. -/
def periodicSupportTransport {L : AddSubgroup HexCoord}
    {V W : Finset (QuotientHexVertex L)} (h : V = W)
    (M : PeriodicSupportMatching V) : PeriodicSupportMatching W := h ▸ M

/-- Matching decoding commutes with support transport. -/
@[simp] theorem periodicSupportTransport_pattern {L : AddSubgroup HexCoord}
    {V W : Finset (QuotientHexVertex L)} (h : V = W)
    (M : PeriodicSupportMatching V) :
    periodicMatchingPattern (periodicSupportTransport h M) = periodicMatchingPattern M := by
  subst W
  rfl

/-- Transport a budgeted tuple along equality of all six supports. -/
def periodicSixTransport {n Θ₁ Θ₂ : ℕ+} {o : Fin 6 → Fin 3}
    {S T : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))}
    {m : ℕ} (h : S = T) (M : PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S m) :
    PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o T m := h ▸ M

/-- Each decoded class is unchanged by support transport. -/
@[simp] theorem periodicSixTransport_pattern {n Θ₁ Θ₂ : ℕ+} {o : Fin 6 → Fin 3}
    {S T : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))}
    {m : ℕ} (h : S = T) (M : PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S m) (i : Fin 6) :
    periodicMatchingPattern ((periodicSixTransport h M).val i) =
      periodicMatchingPattern (M.val i) := by
  subst T
  rfl

/-- The first six decoded supports are the class supports. -/
theorem PeriodicSixUnionPresentation.class_supports_eq {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (fun i => p.budgetedSupports.val.val i.castSucc) =
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i)) := by
  funext i
  change periodicSixUnionSupports p.classes p.remainder i.castSucc = _
  exact Fin.lastCases_castSucc i

/-- The seventh decoded support is the remainder support. -/
theorem PeriodicSixUnionPresentation.remainder_support_eq {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    p.budgetedSupports.val.val 6 = TorusPatterns.lozengePatternSupport p.remainder := by
  change periodicSixUnionSupports p.classes p.remainder (Fin.last 6) = _
  exact Fin.lastCases_last

/-- A geometric source presentation has an exact combined code. -/
def PeriodicSixUnionPresentation.combinedCode {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root :=
  ⟨p.budgetedSupports, p.orientations,
    periodicSixTransport p.class_supports_eq.symm ⟨p.classMatchings, p.exceptional_budget⟩,
    periodicSupportTransport p.remainder_support_eq.symm
      (periodicPatternMatching ⟨p.remainder,
        periodicLozengeMatching_mono p.subsets.2 p.matching, rfl⟩)⟩

/-- Decoding recovers every original lozenge. -/
theorem PeriodicSixUnionPresentation.decode_combinedCode {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    periodicCombinedDecode p.combinedCode = p.tiles := by
  change (Finset.univ.biUnion fun i => periodicMatchingPattern
    ((periodicSixTransport p.class_supports_eq.symm
      ⟨p.classMatchings, p.exceptional_budget⟩).val i)) ∪
      periodicMatchingPattern (periodicSupportTransport p.remainder_support_eq.symm
        (periodicPatternMatching ⟨p.remainder,
          periodicLozengeMatching_mono p.subsets.2 p.matching, rfl⟩)) = p.tiles
  simp only [periodicSixTransport_pattern, periodicSupportTransport_pattern]
  simp only [classMatchings, periodicMatchingPattern_patternMatching]
  exact p.union_eq.symm

/-- Choose a code for each actual pattern, without counting presentations. -/
def periodicSixUnionPatternCode {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (W : periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) :
    PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root := W.property.choose.combinedCode

/-- Different source patterns have different codes. -/
theorem periodicSixUnionPatternCode_injective {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} :
    Function.Injective (periodicSixUnionPatternCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      (R := R) (δ := δ) (κ := κ) (s := s) (root := root)) := by
  intro W Z h
  have hh := congrArg periodicCombinedDecode h
  change periodicCombinedDecode W.property.choose.combinedCode =
    periodicCombinedDecode Z.property.choose.combinedCode at hh
  rw [PeriodicSixUnionPresentation.decode_combinedCode,
    PeriodicSixUnionPresentation.decode_combinedCode,
    W.property.choose_spec, Z.property.choose_spec] at hh
  exact Subtype.ext hh

end

end TiltedIsing.Impl.Lozenge
