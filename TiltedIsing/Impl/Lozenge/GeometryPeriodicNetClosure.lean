-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetBudgets
public import TiltedIsing.Impl.Lozenge.GeometryMeasure
public import TiltedIsing.Impl.Lozenge.GeometryConnected

/-!
# Mixed cells of actual quotient tiling closures

The support in the proof of Lemma 3.9 [`lem:periodic-unions`], is obtained from
the existing honeycomb triangles and the positive-area tiling closure
of §3.1.2 [`sec:fattening`]. Lifting the region includes every period crossing.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

/-- The quotient triangle support of the tiling closure of a torus
region. All lifts are retained. In particular the definition applies to
noncontractible regions (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def quotientTilingClosureSupport (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  exact (Set.toFinite (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
    {v | ∃ e ∈ tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A),
      v = e.1 ∨ v = e.2})).toFinset

/-- Membership is literal membership of a lifted triangle in a selected
lozenge; no boundary triangle is discarded. -/
theorem mem_quotientTilingClosureSupport (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A ↔
      ∃ (u : HexVertex) (e : HexVertex × HexVertex),
        e ∈ tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) ∧
        (u = e.1 ∨ u = e.2) ∧ quotientHex (diagonalLattice n Θ₁ Θ₂) u = v := by
  classical
  simp only [quotientTilingClosureSupport, Set.Finite.mem_toFinset, Set.mem_image,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, ⟨e, he, hu⟩, hv⟩
    exact ⟨u, e, he, hu, hv⟩
  · rintro ⟨u, e, he, hu, hv⟩
    exact ⟨u, ⟨e, he, hu⟩, hv⟩

/-- Anchors of selected quotient triangles are within eight of the
underlying region, by the proved lozenge diameter (§3.1.2 [`sec:fattening`]). -/
theorem quotientClosure_anchor_mem_thickening (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hv : v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A) :
    quotientTriangleAnchor n Θ₁ Θ₂ v ∈ flatTorusThickening n Θ₁ Θ₂ A 8 := by
  obtain ⟨u, e, he, hu, rfl⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A v).mp hv
  obtain ⟨heφ, harea⟩ := he
  have hne : (lozengeRegion e ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, diagonalArea] at harea
  obtain ⟨y, hye, hyA⟩ := hne
  have hanchor : latticePoint u.1 ∈ lozengeRegion e := by
    rcases hu with rfl | rfl
    · exact Or.inl (latticePoint_mem_triangleRegion e.1)
    · exact Or.inr (latticePoint_mem_triangleRegion e.2)
  have hd := lozengeRegion_dist_lt_eight (hφ.1 e heφ) hanchor hye
  apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ A 8 _).mpr
  refine ⟨flatTorusProjection n Θ₁ Θ₂ y, hyA, ?_⟩
  rw [quotientTriangleAnchor_projection]
  have hp := flatTorusDist_projection_le n Θ₁ Θ₂
    (diagonalEuclideanEquiv (latticePoint u.1)) (diagonalEuclideanEquiv y)
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean] at hp
  exact hp.trans_lt hd

/-- An absent quotient triangle has a point outside the lifted region.
This follows from positive triangle area, without a boundary-regularity
or injectivity hypothesis (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotientClosure_exists_trianglePoint_compl (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (u : HexVertex)
    (hu : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∉
      quotientTilingClosureSupport n Θ₁ Θ₂ φ A) :
    ∃ x ∈ triangleRegion u, flatTorusProjection n Θ₁ Θ₂ x ∉ A := by
  classical
  obtain ⟨e, ⟨he, hue⟩, _⟩ := hφ.2 u
  have hnot : e ∉ tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) := by
    intro h
    exact hu ((mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A _).mpr
      ⟨u, e, h, hue, rfl⟩)
  have hz : diagonalArea (lozengeRegion e ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) = 0 := by
    exact le_antisymm (not_lt.mp (fun h => hnot ⟨he, h⟩)) bot_le
  by_contra hn
  push_neg at hn
  have hsub : triangleRegion u ⊆ lozengeRegion e ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A := by
    intro x hx
    refine ⟨?_, hn x hx⟩
    rcases hue with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  have hle : diagonalArea (triangleRegion u) ≤
      diagonalArea (lozengeRegion e ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) := by
    unfold diagonalArea
    gcongr
  rw [hz] at hle
  exact (not_le_of_gt (diagonalArea_triangleRegion_pos u)) hle

/-- An absent quotient triangle has its anchor within eight of the
complement. The estimate includes all lifts and all boundary contacts. -/
theorem quotientClosure_anchor_mem_thickening_compl (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hv : v ∉ quotientTilingClosureSupport n Θ₁ Θ₂ φ A) :
    quotientTriangleAnchor n Θ₁ Θ₂ v ∈ flatTorusThickening n Θ₁ Θ₂ Aᶜ 8 := by
  obtain ⟨u, rfl⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) v
  obtain ⟨x, hx, hxA⟩ := quotientClosure_exists_trianglePoint_compl n Θ₁ Θ₂ φ hφ A u hv
  apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ Aᶜ 8 _).mpr
  refine ⟨flatTorusProjection n Θ₁ Θ₂ x, hxA, ?_⟩
  rw [quotientTriangleAnchor_projection]
  have hp := flatTorusDist_projection_le n Θ₁ Θ₂
    (diagonalEuclideanEquiv (latticePoint u.1)) (diagonalEuclideanEquiv x)
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean] at hp
  have hd := triangleRegion_anchor_dist_le_two u hx
  rw [dist_comm] at hd
  exact (hp.trans hd).trans_lt (by norm_num)

/-- Literal mixed cells of a quotient triangle support (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.mixedSupportCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact N.centers.filter fun c => N.supportLabel V c = 2

/-- Mixed cells of an actual tiling closure lie near both sides of its
underlying region. This is the geometric bridge for the fine-bit budget,
not an added closeness premise (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.mixedClosureCells_subset_transitionCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    N.mixedSupportCells (quotientTilingClosureSupport n Θ₁ Θ₂ φ A) ⊆
      N.transitionCells A 8 := by
  classical
  intro c hc
  obtain ⟨hcN, hlabel⟩ := Finset.mem_filter.mp hc
  let V := quotientTilingClosureSupport n Θ₁ Θ₂ φ A
  have hnfull : ¬ N.cellTriangles c ⊆ V := by
    intro h
    have hfull := (N.supportLabel_full V c).mpr h
    rw [hlabel] at hfull
    norm_num at hfull
  have hndis : ¬ Disjoint (N.cellTriangles c) V := by
    intro h
    have hz : N.supportLabel V c = 0 := by simp [FlatTorusNet.supportLabel, hnfull, h]
    rw [hlabel] at hz
    norm_num at hz
  obtain ⟨u, huc, huV⟩ := Finset.not_disjoint_iff.mp hndis
  obtain ⟨v, hvc, hvV⟩ := Finset.not_subset.mp hnfull
  have huCell : quotientTriangleAnchor n Θ₁ Θ₂ u ∈ N.cell c := by
    have h := N.anchor_mem_ownerCell u
    rwa [(N.mem_cellTriangles c u).mp huc] at h
  have hvCell : quotientTriangleAnchor n Θ₁ Θ₂ v ∈ N.cell c := by
    have h := N.anchor_mem_ownerCell v
    rwa [(N.mem_cellTriangles c v).mp hvc] at h
  apply Finset.mem_inter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hcN, _,
    quotientClosure_anchor_mem_thickening n Θ₁ Θ₂ φ hφ A huV, huCell⟩,
    Finset.mem_filter.mpr ⟨hcN, _,
    quotientClosure_anchor_mem_thickening_compl n Θ₁ Θ₂ φ hφ A hvV, hvCell⟩⟩

/-- The fine-triangle charge for the actual mixed cells of a tiling
closure of a ball union. The boundary proximity is proved above, rather
than supplied as a premise (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.mixedClosureTriangles_ballUnion_area_bound
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 1 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R : ℝ}
    (hR : 0 < R) (hwidth : 8 + 2 * l ≤ R / 2) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    ENNReal.ofReal (periodicNetAreaConstant *
        ((N.cellUnionTriangles (N.mixedSupportCells
          (quotientTilingClosureSupport n Θ₁ Θ₂ φ A))).card : ℝ)) ≤
      ENNReal.ofReal (810 * (8 + 2 * l) / R) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  have hc : (N.cellUnionTriangles (N.mixedSupportCells
      (quotientTilingClosureSupport n Θ₁ Θ₂ φ A))).card ≤
      (N.cellUnionTriangles (N.transitionCells A 8)).card := by
    apply Finset.card_le_card
    apply Finset.biUnion_subset_biUnion_of_subset_left
    exact N.mixedClosureCells_subset_transitionCells φ hφ A
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hc) periodicNetAreaConstant_pos.le)).trans
      (N.transitionTriangles_ballUnion_area_bound hl hsys s hR (by norm_num) hwidth)

/-- An embedded-ball restriction is unnecessary for an upper area bound:
projection to the quotient can only decrease area (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem flatTorusArea_ball_le (n Θ₁ Θ₂ : ℕ+)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) {r : ℝ} (hr : 0 ≤ r) :
    flatTorusArea n Θ₁ Θ₂ (flatTorusBall n Θ₁ Θ₂ c r) ≤
      diagonalAreaFactor * ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [← flatCenterRepresentative_spec c, flatTorusBall_eq_orthonormalRegion,
    flatTorusArea_orthonormalTorusRegion]
  have hp := periodicAreaIn_le_of_fundamentalDomain
    (orthonormalPeriodLattice n Θ₁ Θ₂) (orthonormalPeriodDomain n Θ₁ Θ₂)
      (ball (flatCenterRepresentative c) r) (orthonormalPeriodDomain_fundamentalDomain n Θ₁ Θ₂)
  have hv : volume (ball (flatCenterRepresentative c) r) =
      ENNReal.ofReal (r ^ 2 * Real.pi) := by
    rw [EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]
  rw [hv] at hp
  exact mul_le_mul_right hp _

/-- Finite subadditivity on quotient regions, without measurability
premises on the regions (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem flatTorusArea_biUnion_le (n Θ₁ Θ₂ : ℕ+) {ι : Type*}
    (I : Finset ι) (A : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, flatTorusArea n Θ₁ Θ₂ (A i) := by
  classical
  simp only [flatTorusArea_eq_domain_measure, orthonormalTorusLift_eq_preimage,
    Set.preimage_iUnion, Set.inter_iUnion]
  exact measure_biUnion_finset_le I _

/-- An open region is covered by radius-three balls at the anchors of
its actual quotient tiling-closure support. Positive intersection area
is derived from openness and the existing triangle geometry. -/
theorem quotientClosure_region_subset_anchorBalls (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    {A : Set (FlatDiagonalTorus n Θ₁ Θ₂)} (hA : IsOpen A) :
    A ⊆ ⋃ v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A,
      flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 3 := by
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨u, hxu⟩ := exists_mem_triangleRegion x
  obtain ⟨e, ⟨he, hue⟩, _⟩ := hφ.2 u
  have hpre : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) :=
    hA.preimage continuous_quotient_mk'
  have hpos := diagonalArea_triangleRegion_inter_pos hpre hxu hz
  have hsub : triangleRegion u ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A ⊆
      lozengeRegion e ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A := by
    intro y hy
    refine ⟨?_, hy.2⟩
    rcases hue with rfl | rfl
    · exact Or.inl hy.1
    · exact Or.inr hy.1
  have heU : e ∈ tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) :=
    ⟨he, hpos.trans_le (by unfold diagonalArea; gcongr)⟩
  have huV := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A _).mpr ⟨u, e, heU, hue, rfl⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) u, huV, ?_⟩
  rw [flatTorusBall_eq_dist]
  change flatTorusDist n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ x)
    (quotientTriangleAnchor n Θ₁ Θ₂ (quotientHex (diagonalLattice n Θ₁ Θ₂) u)) < 3
  rw [quotientTriangleAnchor_projection]
  have hp := flatTorusDist_projection_le n Θ₁ Θ₂
    (diagonalEuclideanEquiv x) (diagonalEuclideanEquiv (latticePoint u.1))
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean] at hp
  exact (hp.trans (triangleRegion_anchor_dist_le_two u hxu)).trans_lt (by norm_num)

/-- Area of an actual open region is controlled by the number of its
quotient support triangles. This converts the continuous layer bounds
into the source's discrete size budgets (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotientClosure_area_le_support_card (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    {A : Set (FlatDiagonalTorus n Θ₁ Θ₂)} (hA : IsOpen A) :
    flatTorusArea n Θ₁ Θ₂ A ≤
      (quotientTilingClosureSupport n Θ₁ Θ₂ φ A).card *
        (diagonalAreaFactor * ENNReal.ofReal (9 * Real.pi)) := by
  classical
  calc
    _ ≤ flatTorusArea n Θ₁ Θ₂ (⋃ v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A,
        flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 3) :=
      flatTorusArea_mono n Θ₁ Θ₂ (quotientClosure_region_subset_anchorBalls n Θ₁ Θ₂ φ hφ hA)
    _ ≤ ∑ v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A,
        flatTorusArea n Θ₁ Θ₂ (flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 3) :=
      flatTorusArea_biUnion_le n Θ₁ Θ₂ _ _
    _ ≤ ∑ _v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A,
        diagonalAreaFactor * ENNReal.ofReal (9 * Real.pi) := by
      apply Finset.sum_le_sum
      intro v _
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
        flatTorusArea_ball_le n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) (by norm_num : (0 : ℝ) ≤ 3)
    _ = _ := by simp

/-- The chart normalization cancels from the support-area comparison.
The numerical ratio is absolute and independent of every period. -/
theorem quotientClosure_area_le_support_card_real (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    {A : Set (FlatDiagonalTorus n Θ₁ Θ₂)} (hA : IsOpen A) :
    flatTorusArea n Θ₁ Θ₂ A ≤ ENNReal.ofReal (36 * periodicNetAreaConstant *
      ((quotientTilingClosureSupport n Θ₁ Θ₂ φ A).card : ℝ)) := by
  have h := quotientClosure_area_le_support_card n Θ₁ Θ₂ φ hφ hA
  have he : diagonalAreaFactor * ENNReal.ofReal (9 * Real.pi) =
      ENNReal.ofReal (36 * periodicNetAreaConstant) := by
    rw [show 36 * periodicNetAreaConstant = diagonalAreaFactor.toReal * (9 * Real.pi) by
      unfold periodicNetAreaConstant; ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal diagonalAreaFactor_ne_top]
  rw [he] at h
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) periodicNetAreaConstant_pos.le),
    ENNReal.ofReal_natCast]
  simpa only [mul_comm] using h

/-- The discrete fine-triangle estimate for an actual class support.
This is the mixed-cell part of the source encoding budget; no geometry
or area budget is included as an additional premise. -/
theorem FlatTorusNet.mixedClosureTriangles_ballUnion_card_le
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R : ℝ}
    (hR : 0 < R) (hwidth : 8 + 2 * l ≤ R / 2) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    ((N.cellUnionTriangles (N.mixedSupportCells
        (quotientTilingClosureSupport n Θ₁ Θ₂ φ A))).card : ℝ) ≤
      174960 * (l / R) * ((quotientTilingClosureSupport n Θ₁ Θ₂ φ A).card : ℝ) := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  let V := quotientTilingClosureSupport n Θ₁ Θ₂ φ A
  let q := (N.cellUnionTriangles (N.mixedSupportCells V)).card
  let k := 810 * (8 + 2 * l) / R
  have hA : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_flatTorusBall n Θ₁ Θ₂ _ R
  have ha := quotientClosure_area_le_support_card_real n Θ₁ Θ₂ φ hφ hA
  have hm := N.mixedClosureTriangles_ballUnion_area_bound (by linarith : 1 ≤ l)
    hsys φ hφ s hR hwidth
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hd := periodicNetAreaConstant_pos
  have hprod : ENNReal.ofReal (periodicNetAreaConstant * (q : ℝ)) ≤
      ENNReal.ofReal (k * (36 * periodicNetAreaConstant * (V.card : ℝ))) := by
    rw [ENNReal.ofReal_mul hk]
    exact hm.trans (mul_le_mul_right ha _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  have hq : (q : ℝ) ≤ 36 * k * V.card := by
    apply (mul_le_mul_iff_right₀ hd).mp
    nlinarith [hreal]
  have hkbound : 36 * k ≤ 174960 * (l / R) := by
    have hw : 8 + 2 * l ≤ 6 * l := by linarith
    have hm' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 29160)) hR.le
    calc
      36 * k = 29160 * (8 + 2 * l) / R := by dsimp [k]; ring
      _ ≤ 29160 * (6 * l) / R := hm'
      _ = _ := by ring
  exact hq.trans (mul_le_mul_of_nonneg_right hkbound (Nat.cast_nonneg V.card))

end TiltedIsing.Impl.Lozenge
