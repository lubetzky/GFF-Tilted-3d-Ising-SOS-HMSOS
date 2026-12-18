-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryContainment
public import TiltedIsing.Impl.Lozenge.GeometryClosure

/-!
# Area and coverage in the diagonal chart

The support argument in §3.1.2 [`sec:fattening`] compares a ball union to the tiles of its
closure. The chart below is the existing `diagonalEuclidean`, viewed as a linear
equivalence only to transfer null sets. Triangle and lozenge carriers are unchanged.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Set

/-- The orthonormal chart is injective, as required for area transfer, §2 [`sec:tetris`]. -/
theorem diagonalEuclidean_injective : Function.Injective diagonalEuclidean := by
  intro p q h
  have h₀ := congrArg (fun z : GeometryPlane => z 0) h
  have h₁ := congrArg (fun z : GeometryPlane => z 1) h
  simp only [diagonalEuclidean, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₀ h₁
  have hpq₂ : p.2 = q.2 := (div_left_inj' (by positivity : Real.sqrt 2 ≠ 0)).mp h₁
  have hpq₁ : p.1 = q.1 := by
    have hh := (div_left_inj' (by positivity : Real.sqrt 6 ≠ 0)).mp h₀
    linarith
  exact Prod.ext hpq₁ hpq₂

/-- The existing chart as a continuous linear equivalence, §2 [`sec:tetris`].
This equips the area transfer with no new lozenge representation. -/
noncomputable def diagonalEuclideanEquiv : DiagonalPoint ≃L[ℝ] GeometryPlane :=
  (LinearEquiv.ofBijective
    ({ toFun := diagonalEuclidean
       map_add' := by
         intro p q
         ext i
         fin_cases i <;> simp [diagonalEuclidean] <;> ring
       map_smul' := by
         intro a p
         ext i
         fin_cases i <;> simp [diagonalEuclidean] <;> ring } :
      DiagonalPoint →ₗ[ℝ] GeometryPlane)
    ⟨diagonalEuclidean_injective, diagonalEuclidean_surjective⟩).toContinuousLinearEquiv

/-- The linear equivalence applies as the previously proved chart. -/
@[simp] theorem diagonalEuclideanEquiv_apply (x : DiagonalPoint) :
    diagonalEuclideanEquiv x = diagonalEuclidean x := rfl

/-- Diagonal-area-null sets are Euclidean-area-null in the orthonormal chart,
§3.1.2 [`sec:fattening`]. This holds for arbitrary sets. -/
theorem volume_diagonalEuclidean_image_null {S : Set DiagonalPoint}
    (hS : diagonalArea S = 0) : volume (diagonalEuclidean '' S) = 0 := by
  have hc : ENNReal.ofReal (1 / Real.sqrt 3) ≠ 0 := by positivity
  have hv : volume S = 0 := (mul_eq_zero.mp hS).resolve_left hc
  have hmap : (volume.map diagonalEuclideanEquiv.symm) S = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure
      (volume.map diagonalEuclideanEquiv.symm) volume hv
  have hpre : volume (diagonalEuclideanEquiv.symm ⁻¹' S) = 0 :=
    le_antisymm ((Measure.le_map_apply diagonalEuclideanEquiv.symm.continuous.measurable.aemeasurable S).trans_eq hmap) bot_le
  have heq : diagonalEuclideanEquiv.symm ⁻¹' S = diagonalEuclidean '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨diagonalEuclideanEquiv.symm x, hx,
        by simpa only [← diagonalEuclideanEquiv_apply] using diagonalEuclideanEquiv.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change diagonalEuclideanEquiv.symm (diagonalEuclidean y) ∈ S
      simpa only [← diagonalEuclideanEquiv_apply, ContinuousLinearEquiv.symm_apply_apply] using hy
  rwa [heq] at hpre

/-- Barycentric membership in the white elementary triangle, §2 [`sec:tetris`]. -/
theorem mem_whiteTriangle (p : HexCoord) (u v : ℝ) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    latticePoint p + (u, v) ∈ triangleRegion (whiteVertex p) := by
  let w : Fin 3 → ℝ := ![1 - v, v - u, u]
  let z : Fin 3 → DiagonalPoint :=
    ![latticePoint p, latticePoint p + (0, 1), latticePoint p + (1, 1)]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w] <;> linarith
  have hs : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      z i ∈ convexHull ℝ {latticePoint p, latticePoint p + (0, 1), latticePoint p + (1, 1)} := by
    intro i _
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [z]
  have h := (convex_convexHull ℝ _).sum_mem hw hs hz
  have heq : ∑ i : Fin 3, w i • z i = latticePoint p + (u, v) := by
    ext <;> simp [w, z, Fin.sum_univ_succ, smul_eq_mul] <;> ring
  rw [heq] at h
  simpa only [triangleRegion, whiteVertex, Bool.false_eq_true, ↓reduceIte] using h

/-- Every point of the diagonal plane lies in an elementary triangle of the honeycomb, §2 [`sec:tetris`]. The diagonal of a unit cell may belong to both colors. -/
theorem exists_mem_triangleRegion (x : DiagonalPoint) :
    ∃ v : HexVertex, x ∈ triangleRegion v := by
  let p : HexCoord := (⌊x.1⌋, ⌊x.2⌋)
  have hx₀ : 0 ≤ x.1 - (p.1 : ℝ) := sub_nonneg.mpr (Int.floor_le x.1)
  have hy₀ : 0 ≤ x.2 - (p.2 : ℝ) := sub_nonneg.mpr (Int.floor_le x.2)
  have hx₁ : x.1 - (p.1 : ℝ) ≤ 1 := by
    have h := Int.lt_floor_add_one x.1
    change x.1 - (⌊x.1⌋ : ℝ) ≤ 1
    linarith
  have hy₁ : x.2 - (p.2 : ℝ) ≤ 1 := by
    have h := Int.lt_floor_add_one x.2
    change x.2 - (⌊x.2⌋ : ℝ) ≤ 1
    linarith
  have heq : latticePoint p + (x.1 - p.1, x.2 - p.2) = x := by
    ext <;> simp [latticePoint]
  rcases le_total (x.2 - (p.2 : ℝ)) (x.1 - (p.1 : ℝ)) with h | h
  · exact ⟨blackVertex p, heq ▸ mem_blackTriangle p _ _ hy₀ h hx₁⟩
  · exact ⟨whiteVertex p, heq ▸ mem_whiteTriangle p _ _ hx₀ h hy₁⟩

/-- A perfect matching covers the entire diagonal plane by its actual lozenges,
§2 [`sec:tetris`]. This is the coverage used in the support area comparison at §3.1.2 [`sec:fattening`]. -/
theorem coveredRegion_perfectMatching (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) : coveredRegion φ = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v, hv⟩ := exists_mem_triangleRegion x
  obtain ⟨e, ⟨he, hve⟩, _⟩ := hφ.2 v
  apply Set.mem_iUnion₂.mpr
  refine ⟨e, he, ?_⟩
  rcases hve with rfl | rfl
  · exact Or.inl hv
  · exact Or.inr hv

/-- Outside its positive-area tiling closure, a region has zero area in each tile,
§3.1.2 [`sec:fattening`]. Countability of the honeycomb makes this global, even for
an arbitrary (not necessarily measurable) region. -/
theorem diagonalArea_diff_tilingClosure (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (A : Set DiagonalPoint) :
    diagonalArea (A \ coveredRegion (tilingClosure φ A)) = 0 := by
  classical
  let μ : Measure DiagonalPoint := ENNReal.ofReal (1 / Real.sqrt 3) • volume
  have hz : ∀ e : HexVertex × HexVertex,
      μ (if e ∈ φ \ tilingClosure φ A then lozengeRegion e ∩ A else ∅) = 0 := by
    intro e
    split_ifs with he
    · have hnot : ¬ 0 < diagonalArea (lozengeRegion e ∩ A) := by
        intro hp
        exact he.2 ⟨he.1, hp⟩
      simpa only [μ, Measure.smul_apply, smul_eq_mul, diagonalArea] using
        (le_antisymm (not_lt.mp hnot) bot_le)
    · simp
  have hnull := measure_iUnion_null hz
  have hsub : A \ coveredRegion (tilingClosure φ A) ⊆
      ⋃ e : HexVertex × HexVertex,
        if e ∈ φ \ tilingClosure φ A then lozengeRegion e ∩ A else ∅ := by
    intro x hx
    have hcov : x ∈ coveredRegion φ := by rw [coveredRegion_perfectMatching φ hφ]; trivial
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hcov
    have hn : e ∉ tilingClosure φ A := by
      intro h
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨e, h, hxe⟩)
    apply Set.mem_iUnion.mpr
    refine ⟨e, ?_⟩
    rw [if_pos (show e ∈ φ \ tilingClosure φ A from ⟨he, hn⟩)]
    exact ⟨hxe, hx.1⟩
  have hh := (measure_mono hsub).trans_eq hnull
  exact le_antisymm (by simpa only [μ, Measure.smul_apply, smul_eq_mul, diagonalArea] using hh) bot_le

/-- A triangle contains its integer anchor, §2 [`sec:tetris`]. -/
theorem latticePoint_mem_triangleRegion (v : HexVertex) :
    latticePoint v.1 ∈ triangleRegion v :=
  subset_convexHull ℝ _ (by simp [triangleRegion])

/-- A tile is contained in an absolute-radius Euclidean disk, §3.1.2 [`sec:fattening`]. -/
theorem lozengeRegion_image_subset_ball {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) :
    diagonalEuclidean '' lozengeRegion e ⊆
      Metric.ball (diagonalEuclidean (latticePoint e.1.1)) 8 := by
  rintro z ⟨x, hx, rfl⟩
  exact lozengeRegion_dist_lt_eight he hx (Or.inl (latticePoint_mem_triangleRegion e.1))

/-- Geometric area of a finite pattern is bounded by an absolute constant times
its tile count, §3.1.2 [`sec:fattening`]. No disjointness assumption is
needed for this upper bound. -/
theorem volume_coveredRegion_le (T : Finset (HexVertex × HexVertex))
    (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2) :
    volume (diagonalEuclidean '' coveredRegion (T : Set _)) ≤
      ENNReal.ofReal (64 * Real.pi) * T.card := by
  have heq : diagonalEuclidean '' coveredRegion (T : Set _) =
      ⋃ e ∈ T, diagonalEuclidean '' lozengeRegion e := by
    simp only [coveredRegion, Set.image_iUnion]
    rfl
  rw [heq]
  calc
    _ ≤ ∑ e ∈ T, volume (diagonalEuclidean '' lozengeRegion e) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ T, ENNReal.ofReal (64 * Real.pi) := by
      apply Finset.sum_le_sum
      intro e he
      have h : volume (diagonalEuclidean '' lozengeRegion e) ≤
          volume (Metric.ball (diagonalEuclidean (latticePoint e.1.1)) 8) :=
        measure_mono (lozengeRegion_image_subset_ball (hT e he))
      have hball : volume (Metric.ball (diagonalEuclidean (latticePoint e.1.1)) 8) =
          ENNReal.ofReal (64 * Real.pi) := by
        rw [EuclideanSpace.volume_ball_fin_two,
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8),
          ← ENNReal.ofReal_mul (sq_nonneg (8 : ℝ))]
        norm_num
      rwa [hball] at h
    _ = _ := by simp [mul_comm]

/-- Almost every point of a set belongs to its positive-area tiling closure,
now stated in orthonormal coordinates, §3.1.2 [`sec:fattening`]. -/
theorem volume_diff_euclideanTilingClosure (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (A : Set GeometryPlane) :
    volume (A \ euclideanTilingClosure φ A) = 0 := by
  have hz := volume_diagonalEuclidean_image_null
    (diagonalArea_diff_tilingClosure φ hφ (diagonalEuclidean ⁻¹' A))
  have heq : diagonalEuclidean ''
      ((diagonalEuclidean ⁻¹' A) \ coveredRegion (tilingClosure φ (diagonalEuclidean ⁻¹' A))) =
      A \ euclideanTilingClosure φ A := by
    rw [Set.image_diff diagonalEuclidean_injective,
      Set.image_preimage_eq _ diagonalEuclidean_surjective]
    rfl
  rwa [heq] at hz

/-- The ball-union area used in the support encoding is controlled by the number
of tiles in its closure, §3.1.2 [`sec:fattening`]. This derives the area comparison rather
than postulating it as an extra source hypothesis. -/
theorem volume_le_card_tilingClosure (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (A : Set GeometryPlane)
    (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' A)) :
    volume A ≤ ENNReal.ofReal (64 * Real.pi) * U.card := by
  have hnull := volume_diff_euclideanTilingClosure φ hφ A
  have hle : volume A ≤ volume (euclideanTilingClosure φ A) := by
    calc
      _ ≤ volume (A ∩ euclideanTilingClosure φ A) +
          volume (A \ euclideanTilingClosure φ A) := measure_le_inter_add_sdiff _ _ _
      _ = volume (A ∩ euclideanTilingClosure φ A) := by rw [hnull, add_zero]
      _ ≤ _ := measure_mono Set.inter_subset_right
  apply hle.trans
  rw [euclideanTilingClosure, ← hU]
  apply volume_coveredRegion_le U
  intro e he
  have he' : e ∈ tilingClosure φ (diagonalEuclidean ⁻¹' A) := by
    rw [← hU]
    exact he
  exact hφ.1 e he'.1

/-- Every elementary triangle has positive area, §2 [`sec:tetris`]. This supplies a
point outside a ball union when a triangle is absent from its closure support
in the mixed-cell argument at §3.1.2 [`sec:fattening`]. -/
theorem diagonalArea_triangleRegion_pos (v : HexVertex) :
    0 < diagonalArea (triangleRegion v) := by
  rcases v with ⟨p, b⟩
  cases b
  · let Q : Set DiagonalPoint :=
      Set.Icc ((p.1 : ℝ) + 1 / 4, (p.2 : ℝ) + 1 / 2)
        ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 3 / 4)
    have hsub : Q ⊆ triangleRegion (whiteVertex p) := by
      intro x hx
      have hx' : ((p.1 : ℝ) + 1 / 4 ≤ x.1 ∧ (p.2 : ℝ) + 1 / 2 ≤ x.2) ∧
          (x.1 ≤ (p.1 : ℝ) + 1 / 2 ∧ x.2 ≤ (p.2 : ℝ) + 3 / 4) := hx
      have h := mem_whiteTriangle p (x.1 - p.1) (x.2 - p.2)
        (by linarith [hx'.1.1]) (by linarith [hx'.2.1, hx'.1.2]) (by linarith [hx'.2.2])
      simpa [latticePoint] using h
    have hQ : 0 < volume Q := by
      dsimp [Q]
      rw [Set.Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod]
      simp only [Real.volume_Icc, ENNReal.mul_pos_iff, ENNReal.ofReal_pos]
      constructor <;> linarith
    have hcoeff : 0 < ENNReal.ofReal (1 / Real.sqrt 3) := by positivity
    exact (ENNReal.mul_pos_iff.mpr ⟨hcoeff, hQ⟩).trans_le (by
      unfold diagonalArea
      gcongr
      exact hsub)
  · exact diagonalArea_blackTriangle_pos p

/-- A triangle absent from the support of the actual tiling closure has a point
outside its underlying region, §3.1.2 [`sec:fattening`]. This is derived from positive
triangle area and perfect-matching incidence, without a boundary regularity premise. -/
theorem exists_triangleRegion_notMem_of_notMem_support
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set DiagonalPoint) (U : Finset (HexVertex × HexVertex))
    (hU : (U : Set _) = tilingClosure φ A) (v : HexVertex)
    (hv : v ∉ U.biUnion (fun e => {e.1, e.2})) :
    ∃ x ∈ triangleRegion v, x ∉ A := by
  classical
  obtain ⟨e, ⟨he, hve⟩, _⟩ := hφ.2 v
  have hnot : e ∉ tilingClosure φ A := by
    intro h
    apply hv
    apply Finset.mem_biUnion.mpr
    refine ⟨e, ?_, ?_⟩
    · rw [← hU] at h
      exact h
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hve
  have hz : diagonalArea (lozengeRegion e ∩ A) = 0 := by
    have hnp : ¬ 0 < diagonalArea (lozengeRegion e ∩ A) := fun h => hnot ⟨he, h⟩
    exact le_antisymm (not_lt.mp hnp) bot_le
  by_contra hn
  push_neg at hn
  have hsub : triangleRegion v ⊆ lozengeRegion e ∩ A := by
    intro x hx
    refine ⟨?_, hn x hx⟩
    rcases hve with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  have hle : diagonalArea (triangleRegion v) ≤ diagonalArea (lozengeRegion e ∩ A) := by
    unfold diagonalArea
    gcongr
  rw [hz] at hle
  exact (not_le_of_gt (diagonalArea_triangleRegion_pos v)) hle

end TiltedIsing.Impl.Lozenge
