-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryStack

/-!
# Six orientation classes of the deterministic witness

The grouping and exceptional count in the proof of Proposition 3.6 [`prop:stack-witness`] use the six ordered pairs
of distinct orientations. Centers are the actual centers of retained row tiles.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric SimpleGraph

/-- The six ordered pairs of distinct lozenge orientations, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
def sixTubeClassPair : Fin 6 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- Every row belongs to one of the six ordered classes, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem rowClass_mem_sixTubeClassPair (J : StraightRow) :
    ∃ i : Fin 6, rowClass J = sixTubeClassPair i := by
  rcases J with ⟨p, a, d, l⟩
  fin_cases a <;> fin_cases d
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- A six-class sum equals the sum over all ordered pairs when the three
impossible diagonal classes contribute zero, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem sum_sixTubeClassPair {M : Type*} [AddCommMonoid M]
    (f : Fin 3 × Fin 3 → M) (hf : ∀ a, f (a, a) = 0) :
    (∑ i : Fin 6, f (sixTubeClassPair i)) = ∑ p : Fin 3 × Fin 3, f p := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, sixTubeClassPair, hf]
  abel

/-- Finite Euclidean centers of one class core, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def tubeClassCenters {ι : Type*} [Fintype ι]
    (rows : ι → StraightRow) (p : Fin 3 × Fin 3) : Finset GeometryPlane := by
  classical
  exact (Finset.univ.filter fun j => rowClass (rows j) = p).biUnion fun j =>
    (rows j).tiles.image (fun e => diagonalEuclidean (lozengeCenter e))

/-- The class core is exactly a union of radius-R balls at its recorded centers,
the proof of Proposition 3.6 [`prop:stack-witness`]. The chart is the orthonormal chart of Υ. -/
theorem tubeClassCore_eq_preimage_ballUnion {ι : Type*} [Fintype ι]
    (rows : ι → StraightRow) (p : Fin 3 × Fin 3) (R : ℝ) :
    tubeClassCore rows Finset.univ p R =
      diagonalEuclidean ⁻¹' ballUnion (tubeClassCenters rows p : Set GeometryPlane) R := by
  classical
  ext x
  simp only [tubeClassCore, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
    rowBallUnion, triangularBallUnion, Set.mem_image, Finset.mem_coe,
    Set.mem_preimage, ballUnion, tubeClassCenters, Finset.mem_biUnion,
    Finset.mem_filter, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, hp, c, ⟨e, he, rfl⟩, hx⟩
    refine ⟨diagonalEuclidean (lozengeCenter e), ⟨j, hp, e, he, rfl⟩, ?_⟩
    change x ∈ diagonalEuclidean ⁻¹' ball (diagonalEuclidean (lozengeCenter e)) R
    rwa [diagonalEuclidean_preimage_ball]
  · rintro ⟨c, ⟨j, hp, e, he, rfl⟩, hx⟩
    refine ⟨j, hp, lozengeCenter e, ⟨e, he, rfl⟩, ?_⟩
    rw [← diagonalEuclidean_preimage_ball]
    exact hx

/-- Grouping the tubes into the six actual orientation pairs preserves the union,
the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem iUnion_sixTubeClass {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow) (R : ℝ) :
    (⋃ i : Fin 6, tubeClass φ rows Finset.univ (sixTubeClassPair i) R) =
      ⋃ j : ι, straightTube φ (rows j) R := by
  ext e
  simp only [tubeClass, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · rintro ⟨i, j, _, he⟩
    exact ⟨j, he⟩
  · rintro ⟨j, he⟩
    obtain ⟨i, hi⟩ := rowClass_mem_sixTubeClassPair (rows j)
    exact ⟨i, j, hi, he⟩

/-- `prop:stack-witness#class-exceptional-count`, the proof of Proposition 3.6 [`prop:stack-witness`]. The six-class
presentation is derived from the original stack cover and its deterministic
enlargement. Counts are bounded in terms of `|T|`, hence also `|W|`. -/
theorem stackWitness_classExceptionalCount (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ∃ p : SixUnionPresentation R (C * L / B) (C * R ^ 2 / L)
          (stackEnlargement φ T pieces L R).ncard,
        p.tiling = φ ∧ (p.tiles : Set _) = stackEnlargement φ T pieces L R ∧
        p.remainder = rowRemainder T pieces L ∧
        (∀ i, (p.classes i : Set _) =
          tubeClass φ (retainedRow pieces L) Finset.univ (sixTubeClassPair i) R) ∧
        (∀ i, p.orientations i = (sixTubeClassPair i).2) ∧
        (p.remainder.card : ℝ) ≤ (C * L / B) * T.card ∧
        (∑ i, (((p.classes i).filter fun e =>
          edgeOrientation e.1 e.2 = p.orientations i).card : ℝ)) ≤
            (C * R ^ 2 / L) * T.card ∧
        (∑ i, (((p.classes i).filter fun e =>
          edgeOrientation e.1 e.2 = p.orientations i).card : ℝ)) ≤
            C * R ^ 2 * (retainedRows pieces L).card := by
  classical
  obtain ⟨Cw, hCw, hw⟩ := stackWitness_tubeUnionBounds C₀ hC₀
  obtain ⟨Cn, hCn, hn⟩ := stackEnlargement_countBounds C₀ hC₀
  obtain ⟨Ce, hCe, he⟩ := exceptionalClasses_bound
  let C := max (max Cw Cn) Ce
  have hCwC : Cw ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCnC : Cn ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCeC : Ce ≤ C := le_max_right _ _
  have hC : 0 < C := hCw.trans_le hCwC
  refine ⟨C, hC, ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hconn hcover hpieces hmult hmass
  have hRpos : 0 < R := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRpos)) hL
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  have hLw : Cw * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hCwC (sq_nonneg R)).trans hL
  have hBw : Cw * L ≤ B := (mul_le_mul_of_nonneg_right hCwC hLpos.le).trans hB
  have hLn : Cn * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hCnC (sq_nonneg R)).trans hL
  have hBn : Cn * L ≤ B := (mul_le_mul_of_nonneg_right hCnC hLpos.le).trans hB
  obtain ⟨W, hW, hTW, hWφ, hWconn, _, _⟩ :=
    hw R L B m hR hLw hBw hm ι φ hφ T pieces hT hconn hcover hpieces hmult hmass
  obtain ⟨_, hexc, hrem⟩ :=
    hn R L B m hR hLn hBn hm ι φ hφ T pieces hT hcover hpieces hmult hmass
  let rows := retainedRow pieces L
  let U : Fin 6 → Finset (HexVertex × HexVertex) := fun i =>
    W.filter fun e => e ∈ tubeClass φ rows Finset.univ (sixTubeClassPair i) R
  have hU (i : Fin 6) : (U i : Set _) = tubeClass φ rows Finset.univ (sixTubeClassPair i) R := by
    ext e
    simp only [U, Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact And.right
    · intro he
      refine ⟨?_, he⟩
      rw [← Finset.mem_coe, hW]
      apply Or.inl
      simp only [tubeClass, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at he
      obtain ⟨j, _, hej⟩ := he
      exact Set.mem_iUnion.mpr ⟨j, hej⟩
  have hUnion : W = (Finset.univ.biUnion U) ∪ rowRemainder T pieces L := by
    have hs : (W : Set _) = (⋃ i : Fin 6, (U i : Set _)) ∪
        (rowRemainder T pieces L : Set (HexVertex × HexVertex)) := by
      simp_rw [hU]
      rw [iUnion_sixTubeClass]
      exact hW
    ext e
    have hh := congrArg (fun S : Set (HexVertex × HexVertex) => e ∈ S) hs
    simpa only [Finset.mem_coe, Set.mem_union, Set.mem_iUnion, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and] using (iff_of_eq hh)
  let f : Fin 3 × Fin 3 → ENNReal := fun q =>
    ({e ∈ tubeClass φ rows Finset.univ q R | edgeOrientation e.1 e.2 = q.2}.encard : ENNReal)
  have hdiag : ∀ a, f (a, a) = 0 := by
    intro a
    simp [f, tubeClass_diagonal_empty]
  have hsum : (∑ i : Fin 6, (((U i).filter fun e =>
      edgeOrientation e.1 e.2 = (sixTubeClassPair i).2).card : ENNReal)) =
      ∑ q : Fin 3 × Fin 3, f q := by
    rw [← sum_sixTubeClassPair f hdiag]
    apply Finset.sum_congr rfl
    intro i _
    change _ = (({e ∈ tubeClass φ rows Finset.univ (sixTubeClassPair i) R |
      edgeOrientation e.1 e.2 = (sixTubeClassPair i).2}.encard : ℕ∞) : ENNReal)
    rw [← hU i]
    have hs : {e ∈ (U i : Set (HexVertex × HexVertex)) |
        edgeOrientation e.1 e.2 = (sixTubeClassPair i).2} =
        (((U i).filter fun e => edgeOrientation e.1 e.2 = (sixTubeClassPair i).2) : Set _) := by
      ext e
      simp
    rw [hs, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  let X : ℝ := ∑ i : Fin 6, (((U i).filter fun e =>
    edgeOrientation e.1 e.2 = (sixTubeClassPair i).2).card : ℝ)
  have hXnonneg : 0 ≤ X := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hXcast : ENNReal.ofReal X = ∑ q : Fin 3 × Fin 3, f q := by
    rw [← hsum]
    dsimp [X]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hXT : X ≤ (C * R ^ 2 / L) * T.card := by
    have hh : ENNReal.ofReal X ≤ ENNReal.ofReal ((C * R ^ 2 / L) * T.card) := by
      rw [hXcast]
      apply hexc.trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCnC (sq_nonneg R)) hLpos.le)
        (Nat.cast_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ C * R ^ 2 / L * T.card from
      mul_nonneg (div_nonneg (mul_nonneg hC.le (sq_nonneg R)) hLpos.le) (Nat.cast_nonneg _))).mp hh
  have hrows : ∀ j : ↥(retainedRows pieces L), ((rows j).tiles : Set _) ⊆ φ := by
    intro j e hej
    exact hT (retainedRow_tiles_subset T pieces L hcover j hej)
  have hXk : X ≤ C * R ^ 2 * (retainedRows pieces L).card := by
    have hh := he R hR ↥(retainedRows pieces L) φ hφ rows hrows
    have hc : (Fintype.card ↥(retainedRows pieces L) : ℝ) = (retainedRows pieces L).card := by simp
    rw [← hXcast] at hh
    have hright : ENNReal.ofReal (Ce * R ^ 2) * Fintype.card ↥(retainedRows pieces L) =
        ENNReal.ofReal (Ce * R ^ 2 * (retainedRows pieces L).card) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ Ce * R ^ 2 by positivity), ENNReal.ofReal_natCast]
      simp
    rw [hright] at hh
    apply ((ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ Ce * R ^ 2 * (retainedRows pieces L).card from
        mul_nonneg (mul_nonneg hCe.le (sq_nonneg R)) (Nat.cast_nonneg _))).mp hh).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCeC (sq_nonneg R))
      (Nat.cast_nonneg _)
  have hremC : ((rowRemainder T pieces L).card : ℝ) ≤ C * L / B * T.card := by
    apply hrem.trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCnC hLpos.le) hBpos.le)
      (Nat.cast_nonneg _)
  have hTcard : (T.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hTW
  have hs : (stackEnlargement φ T pieces L R).ncard = W.card := by
    rw [← hW, Set.ncard_coe_finset]
  let p : SixUnionPresentation R (C * L / B) (C * R ^ 2 / L)
      (stackEnlargement φ T pieces L R).ncard :=
    { tiling := φ
      perfect := hφ
      centers := fun i => tubeClassCenters rows (sixTubeClassPair i)
      centers_finite := fun _ => Finset.finite_toSet _
      tiles := W
      remainder := rowRemainder T pieces L
      classes := U
      orientations := fun i => (sixTubeClassPair i).2
      size_eq := hs.symm
      subset_tiling := hWφ
      union_eq := hUnion
      connected := hWconn
      closure_eq := fun i => by
        rw [hU, tubeClass_eq_tilingClosure, tubeClassCore_eq_preimage_ballUnion]
      remainder_le := by rw [hs]; exact hremC.trans (mul_le_mul_of_nonneg_left hTcard (by positivity))
      exceptional_le := by rw [hs]; exact hXT.trans (mul_le_mul_of_nonneg_left hTcard (by positivity)) }
  exact ⟨p, rfl, hW, rfl, hU, fun _ => rfl, hremC, hXT, hXk⟩

end TiltedIsing.Impl.Lozenge

/-!
## `prop:stack-witness#class-exceptional-count`

```lean
theorem stackWitness_classExceptionalCount (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ∃ p : SixUnionPresentation R (C * L / B) (C * R ^ 2 / L)
          (stackEnlargement φ T pieces L R).ncard,
        p.tiling = φ ∧ (p.tiles : Set _) = stackEnlargement φ T pieces L R ∧
        p.remainder = rowRemainder T pieces L ∧
        (∀ i, (p.classes i : Set _) =
          tubeClass φ (retainedRow pieces L) Finset.univ (sixTubeClassPair i) R) ∧
        (∀ i, p.orientations i = (sixTubeClassPair i).2) ∧
        (p.remainder.card : ℝ) ≤ (C * L / B) * T.card ∧
        (∑ i, (((p.classes i).filter fun e =>
          edgeOrientation e.1 e.2 = p.orientations i).card : ℝ)) ≤
            (C * R ^ 2 / L) * T.card ∧
        (∑ i, (((p.classes i).filter fun e =>
          edgeOrientation e.1 e.2 = p.orientations i).card : ℝ)) ≤
            C * R ^ 2 * (retainedRows pieces L).card
```

* Constant scope: `C₀`, `hC₀`, then `∃ C, 0 < C`, before all scales and covers.
* Source scales: `R L B m` with the four source lower bounds.
* Full-plane tiling: `φ` with `IsPerfectHoneycombMatching φ`.
* Original finite connected pattern: `T`, tiling inclusion and connected triangle support.
* Source cover and mass: `pieces`, union equality, piece-count, tile-multiplicity,
  and `B * m ≤ T.card` premises.
* Delta and kappa: the presentation parameters are exactly `C * L / B` and `C * R ^ 2 / L`.
* Constructed witness: `p.tiles` equals the deterministic `stackEnlargement`; `p.tiling = φ`.
* Remainder: `p.remainder = rowRemainder T pieces L`, with the explicit delta-times-|T| bound.
* Six ordered orientation classes: `p.classes i` equals `tubeClass` for `sixTubeClassPair i`.
* Exceptional orientations: `p.orientations i = (sixTubeClassPair i).2`.
* Finite ball cores and tiling closure: `p.centers`, `p.centers_finite`, `p.closure_eq`
  are fields of `SixUnionPresentation`; centers are constructed by `tubeClassCenters`.
* Absolute exceptional bound independent of overlaps: the last conjunct is `CR²k`.
* Normalized exceptional bound: the preceding conjunct is `(CR²/L)|T|`;
  `p.exceptional_le` also gives `κ|W|`.
* All six-unions hypotheses with remainder T₀: the complete `SixUnionPresentation`
  also includes matching inclusion, finite union equality, connectedness, size,
  and `p.remainder_le` (the delta-times-|W| bound).

-/
