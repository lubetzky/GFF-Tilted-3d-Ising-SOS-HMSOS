-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometrySupport
public import TiltedIsing.Impl.Lozenge.GeometryMeasure

/-!
# Geometric packing for the support grid

The parallelogram grid in §3.1.2 [`sec:fattening`] is measured in the triangular metric
induced by Υ (§2 [`sec:tetris`]). Disjoint Euclidean disks inside its cells convert
boundary-layer area estimates into cell counts. The grid uses the existing
triangle ownership convention of `GeometrySupport`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Metric Set

/-- Center of a side-`n` parallelogram cell in diagonal coordinates, §3.1.2 [`sec:fattening`]. -/
noncomputable def supportCellCenter (n : ℕ+) (p : HexCoord) : DiagonalPoint :=
  (((p.1 : ℝ) + 1 / 2) * n, ((p.2 : ℝ) + 1 / 2) * n)

/-- A Euclidean packing disk for a support cell, §3.1.2 [`sec:fattening`]. Its radius is
one quarter of the cell side; distances use the orthonormal chart. -/
noncomputable def supportCellDisk (n : ℕ+) (p : HexCoord) : Set GeometryPlane :=
  ball (diagonalEuclidean (supportCellCenter n p)) ((n : ℝ) / 4)

/-- Distinct cells have well-separated centers in the triangular metric. -/
theorem supportCellCenter_separation (n : ℕ+) {p q : HexCoord} (hpq : p ≠ q) :
    (n : ℝ) ^ 2 / 3 ≤ dist (diagonalEuclidean (supportCellCenter n p))
      (diagonalEuclidean (supportCellCenter n q)) ^ 2 := by
  rw [diagonalEuclidean_dist_sq]
  have hcoord : (1 : ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h
      push_neg at h
      exact hpq (Prod.ext h.1 h.2)
    rcases hne with h | h
    · have hz : 1 ≤ (p.1 - q.1) ^ 2 := by
        rcases lt_or_gt_of_ne h with h | h
        · have hh : p.1 - q.1 ≤ -1 := by omega
          nlinarith
        · have hh : 1 ≤ p.1 - q.1 := by omega
          nlinarith
      have hr : (1 : ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 := by exact_mod_cast hz
      nlinarith [sq_nonneg ((p.2 : ℝ) - q.2)]
    · have hz : 1 ≤ (p.2 - q.2) ^ 2 := by
        rcases lt_or_gt_of_ne h with h | h
        · have hh : p.2 - q.2 ≤ -1 := by omega
          nlinarith
        · have hh : 1 ≤ p.2 - q.2 := by omega
          nlinarith
      have hr : (1 : ℝ) ≤ ((p.2 : ℝ) - q.2) ^ 2 := by exact_mod_cast hz
      nlinarith [sq_nonneg ((p.1 : ℝ) - q.1)]
  have hn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hcoord hn
  dsimp [triangularDistanceSq, supportCellCenter]
  nlinarith [sq_nonneg ((((p.1 : ℝ) + 1 / 2) * n - ((q.1 : ℝ) + 1 / 2) * n) -
    (((p.2 : ℝ) + 1 / 2) * n - ((q.2 : ℝ) + 1 / 2) * n))]

/-- The packing disks of distinct support cells are disjoint, §3.1.2 [`sec:fattening`]. -/
theorem supportCellDisk_pairwiseDisjoint (n : ℕ+) :
    Pairwise (fun p q => Disjoint (supportCellDisk n p) (supportCellDisk n q)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hxp hxq
  have hp : dist x (diagonalEuclidean (supportCellCenter n p)) < (n : ℝ) / 4 := hxp
  have hq : dist x (diagonalEuclidean (supportCellCenter n q)) < (n : ℝ) / 4 := hxq
  have hd := dist_triangle_left (diagonalEuclidean (supportCellCenter n p))
    (diagonalEuclidean (supportCellCenter n q)) x
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hs := supportCellCenter_separation n hpq
  have hb : dist (diagonalEuclidean (supportCellCenter n p))
      (diagonalEuclidean (supportCellCenter n q)) < (n : ℝ) / 2 := by linarith
  nlinarith [dist_nonneg (x := diagonalEuclidean (supportCellCenter n p))
    (y := diagonalEuclidean (supportCellCenter n q))]

/-- Area of each packing disk, in the source's Euclidean plane. -/
theorem volume_supportCellDisk (n : ℕ+) (p : HexCoord) :
    volume (supportCellDisk n p) = ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) := by
  rw [supportCellDisk, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- A finite set of recorded cells costs area proportional to its cardinality,
§3.1.2 [`sec:fattening`]. The containing set may have infinite area. -/
theorem supportCells_packing_bound (n : ℕ+) (P : Finset HexCoord)
    (A : Set GeometryPlane) (hA : ∀ p ∈ P, supportCellDisk n p ⊆ A) :
    ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) * P.card ≤ volume A := by
  have hd : (P : Set HexCoord).PairwiseDisjoint (supportCellDisk n) :=
    fun _ _ _ _ h => supportCellDisk_pairwiseDisjoint n h
  have hu : (⋃ p ∈ P, supportCellDisk n p) ⊆ A := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    exact hA p hp hxp
  calc
    _ = ∑ p ∈ P, volume (supportCellDisk n p) := by
      simp only [volume_supportCellDisk, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = volume (⋃ p ∈ P, supportCellDisk n p) :=
      (measure_biUnion_finset hd (fun _ _ => measurableSet_ball)).symm
    _ ≤ volume A := measure_mono hu

/-- The two-sided boundary layer needed for mixed cells, §3.1.2 [`sec:fattening`].
The inner core uses extended distance, so empty unions require no exception. -/
theorem ballUnion_twoSided_boundary (centers : Set GeometryPlane) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (htR : t ≤ R / 2) :
    volume (thickening t (ballUnion centers R) \ innerCore (ballUnion centers R) t) ≤
      ENNReal.ofReal (5 * t / R) * volume (ballUnion centers R) := by
  let A := ballUnion centers R
  have hsub : thickening t A \ innerCore A t ⊆
      (thickening t A \ A) ∪ (A \ innerCore A t) := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have hq : 0 ≤ t / R := div_nonneg ht hR.le
  have hq1 : t / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
  calc
    _ ≤ volume (thickening t A \ A) + volume (A \ innerCore A t) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * t / R + (t / R) ^ 2) * volume A +
        ENNReal.ofReal (2 * t / R) * volume A :=
      add_le_add (ballUnion_outer_shell centers hR ht)
        (ballUnion_inner_boundary centers hR ht (by linarith))
    _ = ENNReal.ofReal (4 * t / R + (t / R) ^ 2) * volume A := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      have heq : 4 * t / R + (t / R) ^ 2 = 4 * (t / R) + (t / R) ^ 2 := by ring
      have heq' : 5 * t / R = 5 * (t / R) := by ring
      rw [heq, heq']
      nlinarith

/-- A packing disk lies in a slightly wider neighborhood whenever its center is
near the set. This is the geometric enlargement used at §3.1.2 [`sec:fattening`]. -/
theorem supportCellDisk_subset_thickening (n : ℕ+) (p : HexCoord)
    (A : Set GeometryPlane) {d : ℝ}
    (h : diagonalEuclidean (supportCellCenter n p) ∈ thickening d A) :
    supportCellDisk n p ⊆ thickening (d + (n : ℝ) / 4) A := by
  obtain ⟨y, hy, hdy⟩ := mem_thickening_iff.mp h
  intro x hx
  apply mem_thickening_iff.mpr
  refine ⟨y, hy, ?_⟩
  have hx' : dist x (diagonalEuclidean (supportCellCenter n p)) < (n : ℝ) / 4 := hx
  calc
    dist x y ≤ dist x (diagonalEuclidean (supportCellCenter n p)) +
        dist (diagonalEuclidean (supportCellCenter n p)) y := dist_triangle _ _ _
    _ < d + (n : ℝ) / 4 := by linarith

/-- Outer-layer area controls any recorded cells whose centers are near the union
of balls, §3.1.2 [`sec:fattening`]. This estimate does not assume finite area. -/
theorem supportCells_outer_packing (n : ℕ+) (P : Finset HexCoord)
    (centers : Set GeometryPlane) {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (hnear : ∀ p ∈ P,
      diagonalEuclidean (supportCellCenter n p) ∈ thickening d (ballUnion centers R)) :
    ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) * P.card ≤
      ENNReal.ofReal ((1 + (d + (n : ℝ) / 4) / R) ^ 2) *
        volume (ballUnion centers R) := by
  apply (supportCells_packing_bound n P _
    (fun p hp => supportCellDisk_subset_thickening n p _ (hnear p hp))).trans
  exact ballUnion_outer_boundary centers hR (by positivity)

/-- Mixed-cell packing: closeness to both a ball union and its complement forces
the complete packing disks into its two-sided boundary layer, §3.1.2 [`sec:fattening`].
The geometric closeness hypotheses in this helper remain to be established for
actual mixed cells; they are not premises of a source-node declaration. -/
theorem supportCells_mixed_packing (n : ℕ+) (P : Finset HexCoord)
    (centers : Set GeometryPlane) {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (hdR : d + (n : ℝ) / 4 ≤ R / 2)
    (hin : ∀ p ∈ P,
      diagonalEuclidean (supportCellCenter n p) ∈ thickening d (ballUnion centers R))
    (hout : ∀ p ∈ P,
      diagonalEuclidean (supportCellCenter n p) ∈ thickening d (ballUnion centers R)ᶜ) :
    ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) * P.card ≤
      ENNReal.ofReal (5 * (d + (n : ℝ) / 4) / R) * volume (ballUnion centers R) := by
  apply (supportCells_packing_bound n P
    (thickening (d + (n : ℝ) / 4) (ballUnion centers R) \
      innerCore (ballUnion centers R) (d + (n : ℝ) / 4)) ?_).trans
    (ballUnion_twoSided_boundary centers hR (by positivity) hdR)
  intro p hp x hx
  refine ⟨supportCellDisk_subset_thickening n p _ (hin p hp) hx, ?_⟩
  intro hcore
  have hclose := supportCellDisk_subset_thickening n p _ (hout p hp) hx
  exact (not_lt_of_ge hcore.2) (mem_thickening_iff_infEDist_lt.mp hclose)

/-- Every point of a triangle is close to the center of its owning grid cell,
§3.1.2 [`sec:fattening`]. The metric is the one induced by Υ. -/
theorem supportCellCenter_triangle_dist_lt (n : ℕ+) (v : HexVertex)
    {x : DiagonalPoint} (hx : x ∈ triangleRegion v) :
    dist (diagonalEuclidean (supportCellCenter n (supportCell n v)))
      (diagonalEuclidean x) < 4 * (n : ℝ) := by
  have hcell := (mem_cellTriangles n (supportCell n v) v).mpr rfl
  simp only [cellTriangles, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
    and_true] at hcell
  have h₁ : ((supportCell n v).1 : ℝ) * n ≤ (v.1.1 : ℝ) := by
    exact_mod_cast hcell.1.1
  have h₂ : (v.1.1 : ℝ) < (((supportCell n v).1 : ℝ) + 1) * n := by
    exact_mod_cast hcell.1.2
  have h₃ : ((supportCell n v).2 : ℝ) * n ≤ (v.1.2 : ℝ) := by
    exact_mod_cast hcell.2.1
  have h₄ : (v.1.2 : ℝ) < (((supportCell n v).2 : ℝ) + 1) * n := by
    exact_mod_cast hcell.2.2
  have hb := triangleRegion_subset_square v hx
  change ((v.1.1 : ℝ) ≤ x.1 ∧ (v.1.2 : ℝ) ≤ x.2) ∧
    (x.1 ≤ (v.1.1 : ℝ) + 1 ∧ x.2 ≤ (v.1.2 : ℝ) + 1) at hb
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt n.pos)
  let c := supportCellCenter n (supportCell n v)
  have hdx : |c.1 - x.1| ≤ 2 * (n : ℝ) := by
    apply abs_le.mpr
    dsimp [c, supportCellCenter]
    constructor <;> nlinarith [hb.1.1, hb.2.1]
  have hdy : |c.2 - x.2| ≤ 2 * (n : ℝ) := by
    apply abs_le.mpr
    dsimp [c, supportCellCenter]
    constructor <;> nlinarith [hb.1.2, hb.2.2]
  have hsx : (c.1 - x.1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
by
    nlinarith [sq_abs (c.1 - x.1), (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdx]
  have hsy : (c.2 - x.2) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
    nlinarith [sq_abs (c.2 - x.2), (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdy]
  have hd := diagonalEuclidean_dist_sq c x
  dsimp [triangularDistanceSq] at hd
  change dist (diagonalEuclidean c) (diagonalEuclidean x) < 4 * (n : ℝ)
  nlinarith [sq_nonneg (c.1 - x.1 + (c.2 - x.2)),
    dist_nonneg (x := diagonalEuclidean c) (y := diagonalEuclidean x)]

/-- A cell meeting the triangle support of a tiling closure has its center in a
`16 n`-neighborhood of the underlying region, §3.1.2 [`sec:fattening`]. This uses actual
positive-area intersection with the tiles, not an assumed geometric budget. -/
theorem supportCellCenter_near_tilingClosure (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set GeometryPlane) (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' A))
    {p : HexCoord} (hp : p ∈ supportCells n (triangleSupport U)) :
    diagonalEuclidean (supportCellCenter n p) ∈ thickening (16 * (n : ℝ)) A := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  have hve' : v = e.1 ∨ v = e.2 := by simpa only [Finset.mem_insert,
    Finset.mem_singleton] using hve
  have he' : e ∈ tilingClosure φ (diagonalEuclidean ⁻¹' A) := by rw [← hU]; exact he
  have hne : (lozengeRegion e ∩ diagonalEuclidean ⁻¹' A).Nonempty := by
    by_contra hn
    have hpos := he'.2
    simp [Set.not_nonempty_iff_eq_empty.mp hn, diagonalArea] at hpos
  obtain ⟨y, hye, hyA⟩ := hne
  have hva : latticePoint v.1 ∈ lozengeRegion e := by
    rcases hve' with rfl | rfl
    · exact Or.inl (latticePoint_mem_triangleRegion e.1)
    · exact Or.inr (latticePoint_mem_triangleRegion e.2)
  have hanchor := supportCellCenter_triangle_dist_lt n v (latticePoint_mem_triangleRegion v)
  have htile := lozengeRegion_dist_lt_eight (hφ.1 e he'.1) hva hye
  apply mem_thickening_iff.mpr
  refine ⟨diagonalEuclidean y, hyA, ?_⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt n.pos)
  calc
    _ ≤ dist (diagonalEuclidean (supportCellCenter n (supportCell n v)))
        (diagonalEuclidean (latticePoint v.1)) +
        dist (diagonalEuclidean (latticePoint v.1)) (diagonalEuclidean y) :=
      dist_triangle _ _ _
    _ < _ := by linarith

/-- The occupied-cell estimate before division by cell area, §3.1.2 [`sec:fattening`].
The underlying union may have arbitrary centers; the finite closure is the actual
class support. This is the geometric cell-count part of support encoding. -/
theorem supportCells_tilingClosure_packing (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Set GeometryPlane) {R : ℝ} (hR : 0 < R) (hnR : 32 * (n : ℝ) ≤ R)
    (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion centers R)) :
    ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) *
      (supportCells n (triangleSupport U)).card ≤
        ENNReal.ofReal (256 * Real.pi) * U.card := by
  have hp := supportCells_outer_packing n (supportCells n (triangleSupport U)) centers hR
    (by positivity : 0 ≤ 16 * (n : ℝ))
    (fun _ hp => supportCellCenter_near_tilingClosure n φ hφ _ U hU hp)
  have hfrac : 0 ≤ (16 * (n : ℝ) + (n : ℝ) / 4) / R := by positivity
  have hfrac1 : (16 * (n : ℝ) + (n : ℝ) / 4) / R ≤ 1 := by
    apply (div_le_one hR).mpr
    have hn : (0 : ℝ) ≤ n := by positivity
    linarith
  have hcoef : (1 + (16 * (n : ℝ) + (n : ℝ) / 4) / R) ^ 2 ≤ 4 := by
    nlinarith
  calc
    _ ≤ ENNReal.ofReal ((1 + (16 * (n : ℝ) + (n : ℝ) / 4) / R) ^ 2) *
        volume (ballUnion centers R) := hp
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (64 * Real.pi) * U.card) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) (volume_le_card_tilingClosure φ hφ _ U hU)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 2
      ring

/-- Convert the Euclidean disk-packing inequality into a real cell-count bound.
This cancels the absolute disk-area factor, §3.1.2 [`sec:fattening`]. -/
theorem supportCells_card_le_of_packing (n : ℕ+) (P : Finset HexCoord)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) * P.card ≤
      ENNReal.ofReal (Real.pi * a)) :
    (n : ℝ) ^ 2 * P.card ≤ 16 * a := by
  have hcast : ENNReal.ofReal ((Real.pi / 16 * (n : ℝ) ^ 2) * (P.card : ℝ)) ≤
      ENNReal.ofReal (Real.pi * a) := by
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le ha)).mp hcast
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  nlinarith

/-- The actual occupied-cell budget for a class support, §3.1.2 [`sec:fattening`].
The side condition is the source requirement `l ≤ R/C` at the integral grid scale. -/
theorem card_supportCells_tilingClosure (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Set GeometryPlane) {R : ℝ} (hR : 0 < R) (hnR : 32 * (n : ℝ) ≤ R)
    (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion centers R)) :
    (n : ℝ) ^ 2 * (supportCells n (triangleSupport U)).card ≤ 4096 * U.card := by
  have h := supportCells_tilingClosure_packing n φ hφ centers hR hnR U hU
  have h' : ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) *
      (supportCells n (triangleSupport U)).card ≤
        ENNReal.ofReal (Real.pi * (256 * (U.card : ℝ))) := by
    rw [show Real.pi * (256 * (U.card : ℝ)) = (256 * Real.pi) * U.card by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 256 * Real.pi), ENNReal.ofReal_natCast]
    exact h
  have hh := supportCells_card_le_of_packing n _ (by positivity : 0 ≤ 256 * (U.card : ℝ)) h'
  nlinarith

/-- Mixed cells among those actually meeting a support, §3.1.2 [`sec:fattening`]. -/
def mixedSupportCells (n : ℕ+) (V : Finset HexVertex) : Finset HexCoord :=
  (supportCells n V).filter (fun p => supportCellLabel n V p = 2)

/-- The full set of triangles whose class-membership bits are needed in mixed
cells, §3.1.2 [`sec:fattening`]. -/
def mixedGridTriangles (n : ℕ+) (V : Finset HexVertex) : Finset HexVertex :=
  (mixedSupportCells n V).biUnion (cellTriangles n)

/-- Mixed cells contain at most two times their grid area in elementary triangles. -/
theorem card_mixedGridTriangles_le (n : ℕ+) (V : Finset HexVertex) :
    (mixedGridTriangles n V).card ≤ 2 * (n : ℕ) ^ 2 * (mixedSupportCells n V).card := by
  calc
    _ ≤ ∑ p ∈ mixedSupportCells n V, (cellTriangles n p).card := Finset.card_biUnion_le
    _ = _ := by simp [mul_comm]

/-- A mixed cell has its center near the complement of the underlying ball union,
§3.1.2 [`sec:fattening`]. The missing elementary triangle supplies an actual exterior point. -/
theorem mixedSupportCellCenter_near_compl (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set GeometryPlane) (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' A))
    {p : HexCoord} (hp : p ∈ mixedSupportCells n (triangleSupport U)) :
    diagonalEuclidean (supportCellCenter n p) ∈ thickening (16 * (n : ℝ)) Aᶜ := by
  have hlabel := (Finset.mem_filter.mp hp).2
  have hnfull : ¬ cellTriangles n p ⊆ triangleSupport U := by
    intro h
    have hf := (supportCellLabel_full n (triangleSupport U) p).mpr h
    rw [hlabel] at hf
    norm_num at hf
  obtain ⟨v, hvcell, hv⟩ := Finset.not_subset.mp hnfull
  obtain ⟨x, hx, hxA⟩ := exists_triangleRegion_notMem_of_notMem_support φ hφ
    (diagonalEuclidean ⁻¹' A) U hU v hv
  have hd := supportCellCenter_triangle_dist_lt n v hx
  rw [(mem_cellTriangles n p v).mp hvcell] at hd
  apply mem_thickening_iff.mpr
  refine ⟨diagonalEuclidean x, hxA, ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  linarith

/-- Mixed-cell packing for actual class supports, §3.1.2 [`sec:fattening`].
No geometric closeness assumption is added: both sides of the boundary layer
are obtained from the literal full/empty/mixed cell labels. -/
theorem mixedSupportCells_tilingClosure_packing (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Set GeometryPlane) {R : ℝ} (hR : 0 < R) (hnR : 64 * (n : ℝ) ≤ R)
    (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion centers R)) :
    ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) *
      (mixedSupportCells n (triangleSupport U)).card ≤
        ENNReal.ofReal (5200 * Real.pi * (n : ℝ) / R * U.card) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hp := supportCells_mixed_packing n (mixedSupportCells n (triangleSupport U))
    centers hR (by positivity : 0 ≤ 16 * (n : ℝ)) (by linarith :
      16 * (n : ℝ) + (n : ℝ) / 4 ≤ R / 2)
    (fun _ hp => supportCellCenter_near_tilingClosure n φ hφ _ U hU
      (Finset.mem_filter.mp hp).1)
    (fun _ hp => mixedSupportCellCenter_near_compl n φ hφ _ U hU hp)
  calc
    _ ≤ ENNReal.ofReal (5 * (16 * (n : ℝ) + (n : ℝ) / 4) / R) *
        volume (ballUnion centers R) := hp
    _ ≤ ENNReal.ofReal (5 * (16 * (n : ℝ) + (n : ℝ) / 4) / R) *
        (ENNReal.ofReal (64 * Real.pi) * U.card) :=
      mul_le_mul' le_rfl (volume_le_card_tilingClosure φ hφ _ U hU)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_natCast U.card,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 5 * (16 * (n : ℝ) + (n : ℝ) / 4) / R),
        ← ENNReal.ofReal_mul (by positivity :
          0 ≤ 5 * (16 * (n : ℝ) + (n : ℝ) / 4) / R * (64 * Real.pi))]
      congr 1
      ring

/-- The mixed cells contain at most `C (n/R) |U|` triangles, as asserted in
§3.1.2 [`sec:fattening`]. This includes all triangles in each mixed cell, so their exact
class memberships can be recorded with the finite encoding from `GeometrySupport`. -/
theorem card_mixedGridTriangles_tilingClosure (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Set GeometryPlane) {R : ℝ} (hR : 0 < R) (hnR : 64 * (n : ℝ) ≤ R)
    (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion centers R)) :
    ((mixedGridTriangles n (triangleSupport U)).card : ℝ) ≤
      166400 * (n : ℝ) / R * U.card := by
  have hp := mixedSupportCells_tilingClosure_packing n φ hφ centers hR hnR U hU
  have hp' : ENNReal.ofReal (Real.pi / 16 * (n : ℝ) ^ 2) *
      (mixedSupportCells n (triangleSupport U)).card ≤
        ENNReal.ofReal (Real.pi * (5200 * (n : ℝ) / R * U.card)) := by
    convert hp using 1
    congr 1
    ring
  have hq := supportCells_card_le_of_packing n _
    (by positivity : 0 ≤ 5200 * (n : ℝ) / R * (U.card : ℝ)) hp'
  have hc : ((mixedGridTriangles n (triangleSupport U)).card : ℝ) ≤
      2 * (n : ℝ) ^ 2 * (mixedSupportCells n (triangleSupport U)).card := by
    exact_mod_cast card_mixedGridTriangles_le n (triangleSupport U)
  calc
    _ ≤ 2 * ((n : ℝ) ^ 2 * (mixedSupportCells n (triangleSupport U)).card) := by
      simpa only [mul_assoc] using hc
    _ ≤ 2 * (16 * (5200 * (n : ℝ) / R * U.card)) :=
      mul_le_mul_of_nonneg_left hq (by norm_num)
    _ = _ := by ring

end TiltedIsing.Impl.Lozenge
