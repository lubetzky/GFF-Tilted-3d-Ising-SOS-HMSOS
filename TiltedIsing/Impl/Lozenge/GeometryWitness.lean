-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryClasses
public import TiltedIsing.Impl.Lozenge.GeometryTubeSize
public import TiltedIsing.Impl.Lozenge.GeometryContainment

/-!
# Counts for the deterministic stack enlargement

These are the counting ingredients in the proof of Proposition 3.6 [`prop:stack-witness`]. The
retained rows are extracted from the existing indexed cover, with no default row
for singleton pieces. Class unions and tubes use their geometric definitions.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

/-- The row at a retained cover index, the proof of Proposition 3.6 [`prop:stack-witness`]. The index certifies that the
piece is a row; singleton pieces do not receive a replacement or dummy row. -/
theorem retainedRow_exists {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece) (L : ℝ)
    (j : ↥(retainedRows pieces L)) : ∃ J, pieces j.val = Sum.inr J := by
  classical
  have hj := (Finset.mem_filter.mp j.property).2
  cases hp : pieces j.val with
  | inl e => simp [hp] at hj
  | inr J => exact ⟨J, rfl⟩

/-- Extract the unique row at a retained cover index, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def retainedRow {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece) (L : ℝ)
    (j : ↥(retainedRows pieces L)) : StraightRow :=
  (retainedRow_exists pieces L j).choose

/-- Extraction preserves the original cover piece exactly. -/
theorem retainedRow_piece {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece)
    (L : ℝ) (j : ↥(retainedRows pieces L)) :
    pieces j.val = .inr (retainedRow pieces L j) :=
  (retainedRow_exists pieces L j).choose_spec

/-- Every retained row has the source length threshold. -/
theorem retainedRow_length {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece)
    (L : ℝ) (j : ↥(retainedRows pieces L)) :
    L ≤ ((retainedRow pieces L j).length : ℝ) := by
  classical
  have hj := (Finset.mem_filter.mp j.property).2
  simpa only [retainedRow_piece pieces L j] using hj

/-- The deterministic enlargement is the union of all retained tubes with the
uncovered remainder, exactly as in the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def stackEnlargement {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (L R : ℝ) : Set (HexVertex × HexVertex) :=
  (⋃ j : ↥(retainedRows pieces L), straightTube φ (retainedRow pieces L j) R) ∪
    (rowRemainder T pieces L : Set (HexVertex × HexVertex))

/-- The deterministic enlargement contains the original pattern, the proof of Proposition 3.6 [`prop:stack-witness`].
This follows from positive-area row containment and the definition of the remainder. -/
theorem subset_stackEnlargement {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (L : ℝ) {R : ℝ} (hR : 2 ≤ R)
    (hT : (T : Set _) ⊆ φ)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i))) :
    (T : Set _) ⊆ stackEnlargement φ T pieces L R := by
  classical
  intro e he
  by_cases hret : e ∈ (retainedRows pieces L).biUnion (fun i => pieceTiles (pieces i))
  · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp hret
    let j : ↥(retainedRows pieces L) := ⟨i, hi⟩
    have hrow : ((retainedRow pieces L j).tiles : Set _) ⊆ φ := by
      intro f hf
      apply hT
      rw [hcover]
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [show pieces i = .inr (retainedRow pieces L j) from retainedRow_piece pieces L j]
      exact hf
    apply Or.inl
    apply Set.mem_iUnion.mpr
    refine ⟨j, StraightRow.tiles_subset_straightTube _ φ hrow hR ?_⟩
    simpa only [show pieces i = .inr (retainedRow pieces L j) from retainedRow_piece pieces L j,
      pieceTiles, Finset.mem_coe] using hei
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨he, hret⟩)

/-- The remainder also belongs to the enlargement, directly from the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem rowRemainder_subset_stackEnlargement {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (L R : ℝ) :
    (rowRemainder T pieces L : Set _) ⊆ stackEnlargement φ T pieces L R :=
  Set.subset_union_right

/-- A diagonal orientation pair has no rows and hence no class. Thus the nine-pair
notation for a class sum only uses the six off-diagonal pairs, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem tubeClass_diagonal_empty {ι : Type*} (φ : Set (HexVertex × HexVertex))
    (rows : ι → StraightRow) (K : Finset ι) (a : Fin 3) (R : ℝ) :
    tubeClass φ rows K (a, a) R = ∅ := by
  ext e
  simp only [tubeClass, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro ⟨j, _, hp, _⟩
  have ha := congrArg Prod.fst hp
  have hb := congrArg Prod.snd hp
  exact rowExceptionalOrientation_ne (rows j).orientation (rows j).direction
    (hb.trans ha.symm)

/-- Grouping all the tubes into orientation classes does not change their union,
the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem iUnion_tubeClass {ι : Type*} (φ : Set (HexVertex × HexVertex))
    (rows : ι → StraightRow) (K : Finset ι) (R : ℝ) :
    (⋃ p : Fin 3 × Fin 3, tubeClass φ rows K p R) =
      ⋃ j ∈ K, straightTube φ (rows j) R := by
  ext e
  simp only [tubeClass, Set.mem_iUnion]
  exact ⟨fun ⟨_, j, hj, _, he⟩ => ⟨j, hj, he⟩,
    fun ⟨j, hj, he⟩ => ⟨rowClass (rows j), j, hj, rfl, he⟩⟩

/-- The stack enlargement has the six-class decomposition and the prescribed
remainder, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem stackEnlargement_class_decomposition {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (T : Finset (HexVertex × HexVertex))
    (pieces : ι → StackCoverPiece) (L R : ℝ) :
    stackEnlargement φ T pieces L R =
      (⋃ p : Fin 3 × Fin 3,
        tubeClass φ (retainedRow pieces L) Finset.univ p R) ∪
      (rowRemainder T pieces L : Set (HexVertex × HexVertex)) := by
  simp only [stackEnlargement, iUnion_tubeClass, Set.iUnion_true,
    Finset.mem_univ]

/-- Normalizing the absolute exceptional bound by the total-length estimate of
the proof of Proposition 3.6 [`prop:stack-witness`] gives the coefficient in the proof of Proposition 3.6 [`prop:stack-witness`]. This conditional helper records the
length estimate as an ingredient, and is not a declaration for a source node. -/
theorem exceptionalClasses_bound_of_length_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ s L R : ℝ),
      0 ≤ C₀ → 0 ≤ s → 0 < L → 2 ≤ R →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ → ∀ rows : ι → StraightRow,
      (∀ j, ((rows j).tiles : Set _) ⊆ φ) →
      (∀ j, L ≤ ((rows j).length : ℝ)) →
      (∑ j, ((rows j).length : ℝ)) ≤ C₀ * s →
      (∑ p : Fin 3 × Fin 3,
        (({e ∈ tubeClass φ rows Finset.univ p R | edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal)) ≤
        ENNReal.ofReal (C * C₀ * R ^ 2 / L * s) := by
  obtain ⟨C, hC, hb⟩ := exceptionalClasses_bound
  refine ⟨C, hC, ?_⟩
  intro C₀ s L R hC₀ hs hL hR ι _ φ hφ rows hrows hlength hsum
  have hk : (Fintype.card ι : ℝ) * L ≤ C₀ * s := by
    calc
      _ = ∑ _j : ι, L := by simp
      _ ≤ ∑ j : ι, ((rows j).length : ℝ) := Finset.sum_le_sum fun j _ => hlength j
      _ ≤ _ := hsum
  have hn : (Fintype.card ι : ℝ) ≤ C₀ * s / L := (le_div_iff₀ hL).mpr hk
  calc
    _ ≤ ENNReal.ofReal (C * R ^ 2) * Fintype.card ι := hb R hR ι φ hφ rows hrows
    _ = ENNReal.ofReal (C * R ^ 2 * (Fintype.card ι : ℝ)) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ C * R ^ 2 by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * R ^ 2 * (C₀ * s / L)) := by gcongr
    _ = _ := by congr 1; ring

/-- The numerical total-tile bound for a union of long tubes, the proof of Proposition 3.6 [`prop:stack-witness`].
The length budget is a proof ingredient in this conditional helper. -/
theorem tubeUnion_bound_of_length_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ s L R : ℝ),
      0 ≤ C₀ → 0 ≤ s → R ^ 2 ≤ L → 2 ≤ R →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ → ∀ rows : ι → StraightRow,
      (∀ j, L ≤ ((rows j).length : ℝ)) →
      (∑ j, ((rows j).length : ℝ)) ≤ C₀ * s →
      (((⋃ j, straightTube φ (rows j) R).encard : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (C * C₀ * R * s) := by
  classical
  obtain ⟨C, hC, hb⟩ := straightTube_total_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro C₀ s L R hC₀ hs hL hR ι _ φ hφ rows hlength hsum
  have hcount := Set.encard_iUnion_le_of_fintype (fun j => straightTube φ (rows j) R)
  have hcount' := ENat.toENNReal_mono hcount
  change ENat.toENNRealRingHom _ ≤ ENat.toENNRealRingHom _ at hcount'
  have hfinite :
      (((⋃ j, straightTube φ (rows j) R).encard : ℕ∞) : ENNReal) ≤
        ∑ j, ((straightTube φ (rows j) R).encard : ENNReal) := by
    simpa only [map_sum, ENat.toENNRealRingHom_apply] using hcount'
  calc
    _ ≤ ∑ j, ((straightTube φ (rows j) R).encard : ENNReal) := hfinite
    _ ≤ ∑ j, ENNReal.ofReal (2 * C * R * (rows j).length) := by
      apply Finset.sum_le_sum
      intro j _
      apply (hb R hR (rows j) φ hφ).trans
      apply ENNReal.ofReal_le_ofReal
      have hj : R ^ 2 ≤ ((rows j).length : ℝ) := hL.trans (hlength j)
      have hj' : R ^ 2 ≤ R * ((rows j).length : ℝ) := by nlinarith
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hj')]
    _ = ENNReal.ofReal (∑ j, 2 * C * R * ((rows j).length : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    _ = ENNReal.ofReal (2 * C * R * ∑ j, ((rows j).length : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (2 * C * R * (C₀ * s)) := by gcongr
    _ = _ := by congr 1; ring

/-- The extracted row family has the cover's total-length budget, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem retainedRow_sum_length {ι : Type*} [Fintype ι]
    (pieces : ι → StackCoverPiece) (L : ℝ) :
    (∑ j : ↥(retainedRows pieces L), ((retainedRow pieces L j).length : ℝ)) =
      ∑ i ∈ retainedRows pieces L, ((pieceTiles (pieces i)).card : ℝ) := by
  classical
  calc
    _ = ∑ j : ↥(retainedRows pieces L), ((pieceTiles (pieces j.val)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [retainedRow_piece pieces L j]
      simp only [pieceTiles, StraightRow.card_tiles]
    _ = _ := Finset.sum_coe_sort (retainedRows pieces L)
      (fun i : ι => ((pieceTiles (pieces i)).card : ℝ))

/-- The numerical estimates for the source's deterministic enlargement, the proof of Proposition 3.6 [`prop:stack-witness`], derived directly from the original cover hypotheses.
No length-budget or tube-count assumption is added. This is only the counting
part of the witness nodes: connectedness, containment, diameter and the geometric
support-encoding budgets are separate obligations. -/
theorem stackEnlargement_countBounds (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ((stackEnlargement φ T pieces L R).encard : ENNReal) ≤
        ENNReal.ofReal (C * R * T.card) ∧
      (∑ p : Fin 3 × Fin 3,
        (({e ∈ tubeClass φ (retainedRow pieces L) Finset.univ p R |
          edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal)) ≤
        ENNReal.ofReal (C * R ^ 2 / L * T.card) ∧
      ((rowRemainder T pieces L).card : ℝ) ≤ (C * L / B) * T.card := by
  classical
  obtain ⟨Cₜ, hCₜ, htube⟩ := tubeUnion_bound_of_length_sum
  obtain ⟨Cₑ, hCₑ, hexc⟩ := exceptionalClasses_bound_of_length_sum
  let C := (Cₜ + Cₑ + 1) * C₀ + 1
  have hC₀pos : 0 < C₀ := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  have hCt : Cₜ * C₀ + 1 ≤ C := by dsimp [C]; nlinarith
  have hCe : Cₑ * C₀ ≤ C := by dsimp [C]; nlinarith
  have hCC₀ : C₀ ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hcover hpieces hmult hmass
  have hL' : R ^ 2 ≤ L := by nlinarith [sq_nonneg R]
  have hL1 : 1 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  obtain ⟨hrem, hmass', hk, hsum⟩ :=
    longRowSplit T pieces C₀ m B L hC₀ hm hBpos hL1 hcover hpieces hmult hmass
  have hsum' : (∑ j : ↥(retainedRows pieces L),
      ((retainedRow pieces L j).length : ℝ)) ≤ C₀ * T.card := by
    rwa [retainedRow_sum_length]
  have hrows : ∀ j : ↥(retainedRows pieces L),
      ((retainedRow pieces L j).tiles : Set _) ⊆ φ := by
    intro j e he
    apply hT
    rw [hcover]
    apply Finset.mem_biUnion.mpr
    refine ⟨j.val, Finset.mem_univ _, ?_⟩
    rw [retainedRow_piece pieces L j]
    exact he
  have ht := htube C₀ T.card L R hC₀pos.le (by positivity) hL' hR
    ↥(retainedRows pieces L) φ hφ (retainedRow pieces L) (retainedRow_length pieces L) hsum'
  have he := hexc C₀ T.card L R hC₀pos.le (by positivity) hLpos hR
    ↥(retainedRows pieces L) φ hφ (retainedRow pieces L) hrows
    (retainedRow_length pieces L) hsum'
  refine ⟨?_, ?_, ?_⟩
  · have hu := ENat.toENNReal_mono (Set.encard_union_le
        (⋃ j : ↥(retainedRows pieces L), straightTube φ (retainedRow pieces L j) R)
        (rowRemainder T pieces L : Set (HexVertex × HexVertex)))
    change ENat.toENNRealRingHom _ ≤ ENat.toENNRealRingHom _ at hu
    simp only [map_add, ENat.toENNRealRingHom_apply, Set.encard_coe_eq_coe_finsetCard] at hu
    have hremT : ((rowRemainder T pieces L).card : ENNReal) ≤ (T.card : ENNReal) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : rowRemainder T pieces L ⊆ T)
    apply hu.trans
    calc
      _ ≤ ENNReal.ofReal (Cₜ * C₀ * R * T.card) + (T.card : ENNReal) := add_le_add ht hremT
      _ = ENNReal.ofReal ((Cₜ * C₀ * R + 1) * T.card) := by
        rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hcoef : Cₜ * C₀ * R + 1 ≤ C * R := by nlinarith
        exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  · apply he.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
  · apply (hrem.trans hmass').trans
    gcongr

/-- The exceptional and remainder counts normalized by the actual enlargement,
the proof of Proposition 3.6 [`prop:stack-witness`]. The original pattern's containment is proved internally, so the
normalization introduces no additional hypothesis about the enlargement. This is
the numerical part of the class-exceptional node, not the support enumeration. -/
theorem stackEnlargement_normalizedCounts (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      (∑ p : Fin 3 × Fin 3,
        (({e ∈ tubeClass φ (retainedRow pieces L) Finset.univ p R |
          edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal)) ≤
        ENNReal.ofReal (C * R ^ 2 / L) * (stackEnlargement φ T pieces L R).encard ∧
      ((rowRemainder T pieces L).card : ENNReal) ≤
        ENNReal.ofReal (C * L / B) * (stackEnlargement φ T pieces L R).encard ∧
      C * R ^ 2 / L ≤ 1 ∧ C * L / B ≤ 1 := by
  classical
  obtain ⟨C, hC, hb⟩ := stackEnlargement_countBounds C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hcover hpieces hmult hmass
  have hRpos : 0 < R := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRpos)) hL
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  obtain ⟨_, he, hr⟩ := hb R L B m hR hL hB hm ι φ hφ T pieces hT hcover
    hpieces hmult hmass
  have hcard : (T.card : ENNReal) ≤ (stackEnlargement φ T pieces L R).encard := by
    have h := ENat.toENNReal_mono (Set.encard_mono
      (subset_stackEnlargement φ T pieces L hR hT hcover))
    simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using h
  refine ⟨?_, ?_, (div_le_one hLpos).mpr hL, (div_le_one hBpos).mpr hB⟩
  · apply he.trans
    rw [ENNReal.ofReal_mul (show 0 ≤ C * R ^ 2 / L by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl hcard
  · calc
      _ ≤ ENNReal.ofReal (C * L / B * T.card) := by
        simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hr
      _ = ENNReal.ofReal (C * L / B) * (T.card : ENNReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := mul_le_mul' le_rfl hcard

/-- There is a retained long row at the source scales, the proof of Proposition 3.6 [`prop:stack-witness`].
This proof uses the original cover and mass hypotheses, rather than an assumed
nonempty row family. -/
theorem retainedRows_nonempty {ι : Type*} [Fintype ι]
    (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece)
    (C₀ m B L : ℝ) (hC₀ : 1 ≤ C₀) (hm : 1 ≤ m)
    (hL : 1 ≤ L) (hB : C₀ * L < B)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)))
    (hpieces : (Fintype.card ι : ℝ) ≤ C₀ * m)
    (hmult : ∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀)
    (hmass : B * m ≤ T.card) :
    (retainedRows pieces L).Nonempty := by
  classical
  by_contra hn
  have hK : retainedRows pieces L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hBpos : 0 < B := by nlinarith
  have h := (longRowSplit T pieces C₀ m B L hC₀ hm hBpos hL hcover hpieces hmult hmass).1
  have hrem : rowRemainder T pieces L = T := by simp [rowRemainder, hK]
  rw [hrem] at h
  nlinarith

end TiltedIsing.Impl.Lozenge
