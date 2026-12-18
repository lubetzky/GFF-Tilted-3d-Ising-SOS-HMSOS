-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryStackClasses

/-!
# Area and diameter of the deterministic stack witness

The proof of Proposition 3.6 [`prop:stack-witness`] combines the actual connected six-class presentation with the
support-grid diameter bound and proves that at least one row was retained.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric SimpleGraph

/-- `prop:stack-witness#area-diameter`, the proof of Proposition 3.6 [`prop:stack-witness`]. The witness is
identified with the preceding deterministic construction. Both constants are
chosen before the radius and cover and depend only on `C₀`. -/
theorem stackWitness_areaDiameter (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      C * L / B ≤ c / R ^ 2 →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T W : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      (W : Set _) = stackEnlargement φ T pieces L R →
      (retainedRows pieces L).Nonempty ∧ L ≤ (W.card : ℝ) ∧
      c * R * diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤ W.card ∧
      c * R * diam (diagonalEuclidean '' coveredRegion (T : Set _)) ≤
        c * R * diam (diagonalEuclidean '' coveredRegion (W : Set _)) := by
  classical
  obtain ⟨Cp, hCp, hp⟩ := stackWitness_classExceptionalCount C₀ hC₀
  let C := max Cp (C₀ + 1)
  have hCpC : Cp ≤ C := le_max_left _ _
  have hC₀C : C₀ + 1 ≤ C := le_max_right _ _
  have hC : 0 < C := hCp.trans_le hCpC
  refine ⟨C, 1 / 125839360, hC, by norm_num, ?_⟩
  intro R L B m hR hL hB hm hδ ι _ φ hφ T W pieces hT hconn hcover hpieces hmult hmass hW
  have hRpos : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hRpos
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC hR2) hL
  have hL1 : 1 ≤ L := by
    have hC1 : 2 ≤ C := by linarith
    nlinarith
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  have hLp : Cp * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hCpC hR2.le).trans hL
  have hBp : Cp * L ≤ B := (mul_le_mul_of_nonneg_right hCpC hLpos.le).trans hB
  obtain ⟨p, _, hpW, _, _, _, _, _, _⟩ :=
    hp R L B m hR hLp hBp hm ι φ hφ T pieces hT hconn hcover hpieces hmult hmass
  have hpW' : p.tiles = W := Finset.coe_injective (hpW.trans hW.symm)
  have hδp : Cp * L / B * R ^ 2 ≤ 1 := by
    have hsmall := (le_div_iff₀ hR2).mp hδ
    have hcoef : Cp * L / B ≤ C * L / B := by gcongr
    have hh := mul_le_mul_of_nonneg_right hcoef hR2.le
    linarith
  have hrem : (p.remainder.card : ℝ) ≤ (Cp * L / B) * p.tiles.card := by
    simpa only [p.size_eq] using p.remainder_le
  have hd := coveredRegion_diam_le_of_sixUnions hR (show 0 ≤ Cp * L / B by positivity)
    hδp p.tiling p.perfect p.centers p.tiles p.remainder p.classes
    p.union_eq p.connected p.closure_eq hrem
  rw [hpW'] at hd
  have hBstrict : C₀ * L < B := by nlinarith
  have hrows := retainedRows_nonempty T pieces C₀ m B L hC₀ hm hL1 hBstrict
    hcover hpieces hmult hmass
  obtain ⟨j, hj⟩ := hrows
  let J := retainedRow pieces L ⟨j, hj⟩
  have hTW : T ⊆ W := by
    intro e he
    rw [← Finset.mem_coe, hW]
    exact subset_stackEnlargement φ T pieces L hR hT hcover he
  have hJW : J.tiles ⊆ W :=
    (retainedRow_tiles_subset T pieces L hcover ⟨j, hj⟩).trans hTW
  have hlen : L ≤ (W.card : ℝ) := by
    have hcard : (J.length : ℝ) ≤ W.card := by
      exact_mod_cast (by simpa only [StraightRow.card_tiles] using Finset.card_le_card hJW)
    exact (retainedRow_length pieces L ⟨j, hj⟩).trans hcard
  have hdiam := (stackEnlargement_diam_le φ hφ T pieces L hR hT hcover).1
  rw [← hW] at hdiam
  refine ⟨⟨j, hj⟩, hlen, ?_, mul_le_mul_of_nonneg_left hdiam (by positivity)⟩
  have hh := (le_div_iff₀ hRpos).mp hd
  nlinarith

end TiltedIsing.Impl.Lozenge

/-!
## `prop:stack-witness#area-diameter`

```lean
theorem stackWitness_areaDiameter (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      C * L / B ≤ c / R ^ 2 →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T W : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      (W : Set _) = stackEnlargement φ T pieces L R →
      (retainedRows pieces L).Nonempty ∧ L ≤ (W.card : ℝ) ∧
      c * R * diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤ W.card ∧
      c * R * diam (diagonalEuclidean '' coveredRegion (T : Set _)) ≤
        c * R * diam (diagonalEuclidean '' coveredRegion (W : Set _))
```

* Constant scope: `C₀`, `hC₀`, then `∃ C c`, both positive, before all scales and covers.
* Source radius and row length: `2 ≤ R` and `C * R ^ 2 ≤ L`.
* Source cover and mass scales: `C * L ≤ B`, `1 ≤ m`, and `B * m ≤ T.card`.
* Small remainder coefficient: `C * L / B ≤ c / R ^ 2`, exactly delta ≤ c/R².
* Full-plane tiling and finite connected pattern: `φ`, perfect matching, `T`, tiling inclusion,
  and connected induced triangle support.
* Original cover: `pieces`, its union equality, piece-count and tile-multiplicity bounds.
* W as constructed in preceding steps: `(W : Set _) = stackEnlargement φ T pieces L R`.
  This equality identifies the source object; it does not assume a diameter or grid estimate.
* At least one long row: `(retainedRows pieces L).Nonempty`.
* Its length is absorbed by W: `L ≤ (W.card : ℝ)`.
* First area-diameter comparison: `c * R * diam W ≤ W.card` in the Υ chart.
* Second comparison: `c * R * diam T ≤ c * R * diam W` in the same chart.

-/
