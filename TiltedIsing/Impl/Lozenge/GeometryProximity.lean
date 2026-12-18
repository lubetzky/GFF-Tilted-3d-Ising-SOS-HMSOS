-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryWitness
public import TiltedIsing.Impl.Lozenge.GeometryMeasure

/-!
# Proximity of the deterministic stack enlargement

The proof of Proposition 3.6 [`prop:stack-witness`] bounds every point of a tube by its distance to the original row.
All distances below use the Euclidean chart of the diagonal-plane metric.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Metric Set

/-- A row tile's center is within four Euclidean units of its black anchor,
the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem rowCenter_dist_anchor_lt (J : StraightRow) (k : ℕ) :
    dist (diagonalEuclidean (lozengeCenter (J.tile k)))
      (diagonalEuclidean (latticePoint (J.tile k).1.1)) < 4 := by
  have hc := lozengeCenter_coordinate_bounds
    (J.start + k • rowStep J.orientation J.direction) J.orientation
  change |(lozengeCenter (J.tile k)).1 - (latticePoint (J.tile k).1.1).1| ≤ 2 ∧
    |(lozengeCenter (J.tile k)).2 - (latticePoint (J.tile k).1.1).2| ≤ 2 at hc
  have hx : ((lozengeCenter (J.tile k)).1 - (latticePoint (J.tile k).1.1).1) ^ 2 ≤ 4 := by
    nlinarith [sq_abs ((lozengeCenter (J.tile k)).1 - (latticePoint (J.tile k).1.1).1),
      abs_nonneg ((lozengeCenter (J.tile k)).1 - (latticePoint (J.tile k).1.1).1)]
  have hy : ((lozengeCenter (J.tile k)).2 - (latticePoint (J.tile k).1.1).2) ^ 2 ≤ 4 := by
    nlinarith [sq_abs ((lozengeCenter (J.tile k)).2 - (latticePoint (J.tile k).1.1).2),
      abs_nonneg ((lozengeCenter (J.tile k)).2 - (latticePoint (J.tile k).1.1).2)]
  have hd := diagonalEuclidean_dist_sq (lozengeCenter (J.tile k))
    (latticePoint (J.tile k).1.1)
  dsimp [triangularDistanceSq] at hd
  nlinarith [dist_nonneg (x := diagonalEuclidean (lozengeCenter (J.tile k)))
    (y := diagonalEuclidean (latticePoint (J.tile k).1.1)),
    sq_nonneg (((lozengeCenter (J.tile k)).1 - (latticePoint (J.tile k).1.1).1) +
      ((lozengeCenter (J.tile k)).2 - (latticePoint (J.tile k).1.1).2))]

/-- The geometric core stays close to its actual row, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem rowBallUnion_subset_thickening (J : StraightRow) (R : ℝ) :
    diagonalEuclidean '' rowBallUnion J R ⊆
      thickening (R + 4) (diagonalEuclidean '' coveredRegion (J.tiles : Set _)) := by
  rintro z ⟨x, hx, rfl⟩
  change ∃ c ∈ lozengeCenter '' (J.tiles : Set (HexVertex × HexVertex)), x ∈ triangularBall c R at hx
  obtain ⟨c, ⟨e, he, rfl⟩, hxc⟩ := hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  have hball : dist (diagonalEuclidean x) (diagonalEuclidean (lozengeCenter (J.tile k))) < R := by
    have h := diagonalEuclidean_preimage_ball (lozengeCenter (J.tile k)) R
    rw [← h] at hxc
    exact hxc
  have hanchor : latticePoint (J.tile k).1.1 ∈ coveredRegion (J.tiles : Set _) := by
    apply Set.mem_iUnion₂.mpr
    exact ⟨J.tile k, Finset.mem_image.mpr ⟨k, hk, rfl⟩,
      Or.inl (latticePoint_mem_triangleRegion _)⟩
  apply mem_thickening_iff.mpr
  refine ⟨diagonalEuclidean (latticePoint (J.tile k).1.1),
    Set.mem_image_of_mem _ hanchor, ?_⟩
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hball (rowCenter_dist_anchor_lt J k))

/-- Positive-area tiling closure adds at most eight to the distance from the core,
so a straight tube is within `R+12` of its row, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem straightTube_subset_thickening (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (R : ℝ) :
    diagonalEuclidean '' coveredRegion (straightTube φ J R) ⊆
      thickening (R + 12) (diagonalEuclidean '' coveredRegion (J.tiles : Set _)) := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨e, ⟨heφ, harea⟩, hxe⟩ := Set.mem_iUnion₂.mp hx
  have hne : (lozengeRegion e ∩ rowBallUnion J R).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, diagonalArea] at harea
  obtain ⟨y, hye, hy⟩ := hne
  have hy' := rowBallUnion_subset_thickening J R (Set.mem_image_of_mem diagonalEuclidean hy)
  obtain ⟨a, ha, hya⟩ := mem_thickening_iff.mp hy'
  apply mem_thickening_iff.mpr
  refine ⟨a, ha, ?_⟩
  have hxy := lozengeRegion_dist_lt_eight (hφ.1 e heφ) hxe hye
  have ht := dist_triangle (diagonalEuclidean x) (diagonalEuclidean y) a
  linarith

/-- Every point of the deterministic enlargement is within `7R` of the original
pattern, derived from the original cover itself, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem stackEnlargement_subset_thickening {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece)
    (L : ℝ) {R : ℝ} (hR : 2 ≤ R)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i))) :
    diagonalEuclidean '' coveredRegion (stackEnlargement φ T pieces L R) ⊆
      thickening (7 * R) (diagonalEuclidean '' coveredRegion (T : Set _)) := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
  rcases he with he | he
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
    have hrowT : ((retainedRow pieces L j).tiles : Set (HexVertex × HexVertex)) ⊆
        (T : Set (HexVertex × HexVertex)) := by
      intro f hf
      rw [hcover]
      apply Finset.mem_biUnion.mpr
      refine ⟨j.val, Finset.mem_univ _, ?_⟩
      rwa [retainedRow_piece pieces L j]
    have hx' := straightTube_subset_thickening φ hφ (retainedRow pieces L j) R
      ⟨x, Set.mem_iUnion₂.mpr ⟨e, hj, hxe⟩, rfl⟩
    apply (thickening_mono (show R + 12 ≤ 7 * R by linarith) _)
    apply (thickening_subset_of_subset _ ?_) hx'
    exact Set.image_mono (by
      intro y hy
      obtain ⟨f, hf, hyf⟩ := Set.mem_iUnion₂.mp hy
      exact Set.mem_iUnion₂.mpr ⟨f, hrowT hf, hyf⟩)
  · apply self_subset_thickening (show 0 < 7 * R by linarith)
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨e, (Finset.mem_sdiff.mp he).1, hxe⟩, rfl⟩

/-- Finite geometric lozenge patterns are bounded in the source Euclidean metric. -/
theorem coveredRegion_isBounded (T : Finset (HexVertex × HexVertex))
    (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2) :
    Bornology.IsBounded (diagonalEuclidean '' coveredRegion (T : Set _)) := by
  have hb : Bornology.IsBounded
      (⋃ e ∈ T, ball (diagonalEuclidean (latticePoint e.1.1)) 8) :=
    (Bornology.isBounded_biUnion_finset T).mpr (fun _ _ => isBounded_ball)
  apply hb.subset
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨e, he,
    lozengeRegion_image_subset_ball (hT e he) ⟨x, hxe, rfl⟩⟩

/-- The deterministic source enlargement satisfies the two diameter comparisons of
the proof of Proposition 3.6 [`prop:stack-witness`]. Its graph connectedness is a separate obligation. -/
theorem stackEnlargement_diam_le {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece)
    (L : ℝ) {R : ℝ} (hR : 2 ≤ R) (hT : (T : Set _) ⊆ φ)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i))) :
    diam (diagonalEuclidean '' coveredRegion (T : Set _)) ≤
      diam (diagonalEuclidean '' coveredRegion (stackEnlargement φ T pieces L R)) ∧
    diam (diagonalEuclidean '' coveredRegion (stackEnlargement φ T pieces L R)) ≤
      diam (diagonalEuclidean '' coveredRegion (T : Set _)) + 14 * R := by
  have hb := coveredRegion_isBounded T (fun e he => hφ.1 e (hT he))
  have hc := stackEnlargement_subset_thickening φ hφ T pieces L hR hcover
  have hbw := hb.thickening.subset hc
  constructor
  · apply diam_mono ?_ hbw
    apply Set.image_mono
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨e, subset_stackEnlargement φ T pieces L hR hT hcover he, hxe⟩
  · apply (diam_mono hc hb.thickening).trans
    have h := diam_thickening_le (diagonalEuclidean '' coveredRegion (T : Set _))
      (show 0 ≤ 7 * R by linarith)
    linarith

/-- The entire straight tube is finite, by its explicit midpoint-window injection. -/
theorem straightTube_finite (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) {R : ℝ} (hR : 2 ≤ R) :
    (straightTube φ J R).Finite :=
  Set.finite_of_encard_le_coe (straightTube_encard_window φ hφ J hR)

/-- The deterministic enlargement is a finite patch of the original tiling,
the proof of Proposition 3.6 [`prop:stack-witness`]. No length or multiplicity bound is needed for finiteness. -/
theorem stackEnlargement_finite_subset {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece)
    (L : ℝ) {R : ℝ} (hR : 2 ≤ R) (hT : (T : Set _) ⊆ φ) :
    (stackEnlargement φ T pieces L R).Finite ∧ stackEnlargement φ T pieces L R ⊆ φ := by
  constructor
  · apply Set.Finite.union
    · exact Set.finite_iUnion (fun j => straightTube_finite φ hφ (retainedRow pieces L j) hR)
    · exact Finset.finite_toSet _
  · intro e he
    rcases he with he | he
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      exact hj.1
    · exact hT (Finset.mem_sdiff.mp he).1

/-- All quantitative tube-union clauses of the proof of Proposition 3.6 [`prop:stack-witness`] from the original
cover hypotheses. The only unasserted clause of that node is graph connectedness;
this helper is deliberately not named as the source node. -/
theorem stackEnlargement_quantitativeBounds (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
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
      (stackEnlargement φ T pieces L R).Finite ∧
      (T : Set _) ⊆ stackEnlargement φ T pieces L R ∧
      stackEnlargement φ T pieces L R ⊆ φ ∧
      diam (diagonalEuclidean '' coveredRegion (stackEnlargement φ T pieces L R)) ≤
        diam (diagonalEuclidean '' coveredRegion (T : Set _)) + C * R ∧
      ((stackEnlargement φ T pieces L R).encard : ENNReal) ≤
        ENNReal.ofReal (C * R * T.card) := by
  obtain ⟨C, hC, hb⟩ := stackEnlargement_countBounds C₀ hC₀
  refine ⟨max C 14, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hcover hpieces hmult hmass
  have hLpos : 0 < L := lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le hC (le_max_left _ _)) (sq_pos_of_pos (by linarith))) hL
  have hL' : C * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right (le_max_left C 14) (sq_nonneg R)).trans hL
  have hB' : C * L ≤ B := (mul_le_mul_of_nonneg_right (le_max_left C 14) hLpos.le).trans hB
  have hf := stackEnlargement_finite_subset φ hφ T pieces L hR hT
  have hd := (stackEnlargement_diam_le φ hφ T pieces L hR hT hcover).2
  have hc := (hb R L B m hR hL' hB' hm ι φ hφ T pieces hT hcover hpieces hmult hmass).1
  refine ⟨hf.1, subset_stackEnlargement φ T pieces L hR hT hcover, hf.2, ?_, ?_⟩
  · apply hd.trans
    gcongr
    exact le_max_right C 14
  · apply hc.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact le_max_left C 14

end TiltedIsing.Impl.Lozenge
