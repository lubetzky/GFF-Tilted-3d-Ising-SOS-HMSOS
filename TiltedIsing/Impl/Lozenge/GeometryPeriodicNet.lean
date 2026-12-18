-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBoundaryLayer
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# The metric and finite nets of the diagonal torus

The net in the proof of Lemma 3.9 [`lem:periodic-unions`], uses the flat metric,
not the coordinate product metric. We use the existing orthonormal quotient
chart of the diagonal torus. Closed Voronoi cells retain ties.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory
open scoped NNReal ENNReal

instance orthonormalPeriodLatticeIsClosed (n Θ₁ Θ₂ : ℕ+) :
    IsClosed (orthonormalPeriodLattice n Θ₁ Θ₂ : Set GeometryPlane) :=
  isClosed_orthonormalPeriodLattice n Θ₁ Θ₂

/-- Flat distance on the existing diagonal torus, in its orthonormal quotient
chart (the proof of Lemma 3.9 [`lem:periodic-unions`]). No coordinate product distance is used. -/
noncomputable def flatTorusDist (n Θ₁ Θ₂ : ℕ+)
    (x y : FlatDiagonalTorus n Θ₁ Θ₂) : ℝ :=
  dist (orthonormalTorusEquiv n Θ₁ Θ₂ x) (orthonormalTorusEquiv n Θ₁ Θ₂ y)

/-- Distance decreases under projection from the Euclidean cover. -/
theorem flatTorusDist_projection_le (n Θ₁ Θ₂ : ℕ+) (x y : GeometryPlane) :
    flatTorusDist n Θ₁ Θ₂ (orthonormalTorusProjection n Θ₁ Θ₂ x)
      (orthonormalTorusProjection n Θ₁ Θ₂ y) ≤ dist x y := by
  simp only [flatTorusDist, orthonormalTorusProjection, AddEquiv.apply_symm_apply]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The metric balls agree with the previously defined flat balls, for every
radius, including nonpositive radii and balls crossing a period boundary. -/
theorem flatTorusBall_eq_dist (n Θ₁ Θ₂ : ℕ+)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ) :
    flatTorusBall n Θ₁ Θ₂ c r = {x | flatTorusDist n Θ₁ Θ₂ x c < r} := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective c
  change flatTorusBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ p) r =
    {x | flatTorusDist n Θ₁ Θ₂ x (flatTorusProjection n Θ₁ Θ₂ p) < r}
  let y := diagonalEuclideanEquiv p
  have hy : orthonormalTorusProjection n Θ₁ Θ₂ y = flatTorusProjection n Θ₁ Θ₂ p :=
    orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂ p
  rw [← hy, flatTorusBall_eq_orthonormalRegion, orthonormalTorusRegion_eq_image]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (flatTorusDist_projection_le n Θ₁ Θ₂ z y).trans_lt hz
  · intro hx
    let e := orthonormalTorusEquiv n Θ₁ Θ₂
    have hn : ‖e x - e (orthonormalTorusProjection n Θ₁ Θ₂ y)‖ < r := by
      change dist (e x) (e (orthonormalTorusProjection n Θ₁ Θ₂ y)) < r at hx
      rwa [dist_eq_norm] at hx
    obtain ⟨z, hz, hzr⟩ := QuotientAddGroup.norm_lt_iff.mp hn
    refine ⟨z + y, ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hzr
    · apply e.injective
      simp only [e, orthonormalTorusProjection, AddEquiv.apply_symm_apply]
      change QuotientAddGroup.mk (z + y) = e x
      rw [QuotientAddGroup.mk_add, hz]
      simpa only [e, orthonormalTorusProjection, AddEquiv.apply_symm_apply] using
        (sub_add_cancel (e x) (QuotientAddGroup.mk y))

/-- The orthonormal quotient chart is compact: its projection is continuous
and periodic under the actual integer-span period lattice (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem isCompact_orthonormalTorus_univ (n Θ₁ Θ₂ : ℕ+) :
    IsCompact (Set.univ : Set (GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)) := by
  let b := realDiagonalPeriodBasis n Θ₁ Θ₂
  let L := Submodule.span ℤ (Set.range b)
  let f : DiagonalPoint → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂ :=
    fun x => QuotientAddGroup.mk (diagonalEuclideanEquiv x)
  have hf : Continuous f := continuous_quotient_mk'.comp diagonalEuclideanEquiv.continuous
  have hper : ∀ z w, w ∈ L → f (z + w) = f z := by
    intro z w hw
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hw' : w ∈ (diagonalLattice n Θ₁ Θ₂).map realHexHom := by
      rw [realDiagonalLattice_eq_zspan]
      exact hw
    have he : diagonalEuclideanEquiv w ∈ orthonormalPeriodLattice n Θ₁ Θ₂ :=
      ⟨w, hw', rfl⟩
    simpa only [map_add, add_sub_cancel_left] using he
  have h := IsZLattice.isCompact_range_of_periodic L f hf hper
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨diagonalEuclideanEquiv.symm y, ?_⟩
    change QuotientAddGroup.mk (diagonalEuclideanEquiv (diagonalEuclideanEquiv.symm y)) = _
    rw [diagonalEuclideanEquiv.apply_symm_apply]
  simpa only [Set.range_eq_univ.mpr hsurj] using h

/-- A compact metric space has a finite separated net. This helper uses the
maximal-cardinality separated set, whose covering property is derived, not
assumed. Separation is strict (`l < dist`); covering uses closed radius `l`
balls, a harmless choice for the constants in the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem exists_finite_separated_cover {X : Type*} [PseudoMetricSpace X]
    (hX : IsCompact (Set.univ : Set X)) (l : ℝ≥0) (hl : 0 < l) :
    ∃ N : Set X, N.Finite ∧ Metric.IsSeparated l N ∧ Metric.IsCover l Set.univ N := by
  obtain ⟨K, _, hK, hcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (by positivity : l / 2 ≠ 0) hX
  have hpacking : Metric.packingNumber l (Set.univ : Set X) ≠ ⊤ := by
    have hbound := Metric.packingNumber_two_mul_le_externalCoveringNumber (l / 2)
      (Set.univ : Set X)
    rw [show 2 * (l / 2) = l by ring] at hbound
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hK)
      (hbound.trans hcover.externalCoveringNumber_le_encard)
  obtain ⟨N, _, hN, hsep, _⟩ := Metric.exists_set_encard_eq_packingNumber hpacking
  refine ⟨Metric.maximalSeparatedSet l Set.univ, ?_,
    Metric.isSeparated_maximalSeparatedSet, Metric.isCover_maximalSeparatedSet hpacking⟩
  apply Set.encard_ne_top_iff.mp
  rw [Metric.encard_maximalSeparatedSet hpacking]
  exact hpacking

/-- A finite flat net on the torus, with the two defining properties
of a maximal separated net (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
structure FlatTorusNet (n Θ₁ Θ₂ : ℕ+) (l : ℝ) where
  centers : Finset (FlatDiagonalTorus n Θ₁ Θ₂)
  separated : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → l < flatTorusDist n Θ₁ Θ₂ c d
  covers : ∀ x, ∃ c ∈ centers, flatTorusDist n Θ₁ Θ₂ x c ≤ l

/-- Separation and the derived covering property make the net maximal under
inclusion among strictly `l`-separated sets, as required in the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem FlatTorusNet.maximal_separated {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (S : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hsub : (N.centers : Set _) ⊆ S)
    (hsep : S.Pairwise (fun c d => l < flatTorusDist n Θ₁ Θ₂ c d)) :
    S = (N.centers : Set _) := by
  apply Set.Subset.antisymm _ hsub
  intro x hx
  obtain ⟨c, hc, hxc⟩ := N.covers x
  by_contra hnot
  have hne : x ≠ c := by intro h; subst x; exact hnot hc
  exact (not_lt_of_ge hxc) (hsep hx (hsub hc) hne)

/-- Nets exist at every positive scale, without a contractibility assumption. -/
theorem exists_flatTorusNet (n Θ₁ Θ₂ : ℕ+) {l : ℝ} (hl : 0 < l) :
    Nonempty (FlatTorusNet n Θ₁ Θ₂ l) := by
  classical
  let e := orthonormalTorusEquiv n Θ₁ Θ₂
  let ε : ℝ≥0 := ⟨l, hl.le⟩
  obtain ⟨N, hN, hsep, hcover⟩ := exists_finite_separated_cover
    (isCompact_orthonormalTorus_univ n Θ₁ Θ₂) ε hl
  refine ⟨⟨hN.toFinset.image e.symm, ?_, ?_⟩⟩
  · intro c hc d hd hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
    have hab : a ≠ b := fun h => hne (congrArg e.symm h)
    have h := hsep (hN.mem_toFinset.mp ha) (hN.mem_toFinset.mp hb) hab
    have h' : ε < nndist a b := ENNReal.coe_lt_coe.mp h
    have hreal : l < dist a b := h'
    simpa only [flatTorusDist, e, AddEquiv.apply_symm_apply] using
      hreal
  · intro x
    obtain ⟨c, hc, hdist⟩ := hcover (Set.mem_univ (e x))
    refine ⟨e.symm c, Finset.mem_image.mpr ⟨c, hN.mem_toFinset.mpr hc, rfl⟩, ?_⟩
    have h' : nndist (e x) c ≤ ε := ENNReal.coe_le_coe.mp hdist
    have hreal : dist (e x) c ≤ l := h'
    simpa only [flatTorusDist, e, AddEquiv.apply_symm_apply] using
      hreal

/-- Closed nearest-center cells on the flat quotient, with all nearest-center
ties retained (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def FlatTorusNet.cell {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  {x | ∀ d ∈ N.centers, flatTorusDist n Θ₁ Θ₂ x c ≤ flatTorusDist n Θ₁ Θ₂ x d}

/-- Every closed cell stays within covering radius of its center. -/
theorem FlatTorusNet.cell_subset_closedBall {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    N.cell c ⊆ {x | flatTorusDist n Θ₁ Θ₂ x c ≤ l} := by
  intro x hx
  obtain ⟨d, hd, hdist⟩ := N.covers x
  exact (hx d hd).trans hdist

/-- Closed-cell diameter is at most twice the net scale, uniformly in all
torus parameters (the diameter clause of the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.cell_dist_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c x y : FlatDiagonalTorus n Θ₁ Θ₂)
    (hx : x ∈ N.cell c) (hy : y ∈ N.cell c) :
    flatTorusDist n Θ₁ Θ₂ x y ≤ 2 * l := by
  have hx' := N.cell_subset_closedBall c hx
  have hy' := N.cell_subset_closedBall c hy
  change flatTorusDist n Θ₁ Θ₂ x c ≤ l at hx'
  change flatTorusDist n Θ₁ Θ₂ y c ≤ l at hy'
  have h := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ x)
    (orthonormalTorusEquiv n Θ₁ Θ₂ c) (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  change flatTorusDist n Θ₁ Θ₂ x y ≤
    flatTorusDist n Θ₁ Θ₂ x c + flatTorusDist n Θ₁ Θ₂ c y at h
  have hsym : flatTorusDist n Θ₁ Θ₂ c y = flatTorusDist n Θ₁ Θ₂ y c := dist_comm _ _
  linarith

/-- The open half-scale ball lies in its center's closed Voronoi cell. This
is the geometric inclusion needed for the lower area bound in the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem FlatTorusNet.ball_subset_cell {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂)
    (hc : c ∈ N.centers) : flatTorusBall n Θ₁ Θ₂ c (l / 2) ⊆ N.cell c := by
  rw [flatTorusBall_eq_dist]
  intro x hx d hd
  by_cases hcd : c = d
  · subst d; rfl
  · have hsep := N.separated c hc d hd hcd
    have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ c)
      (orthonormalTorusEquiv n Θ₁ Θ₂ x) (orthonormalTorusEquiv n Θ₁ Θ₂ d)
    change flatTorusDist n Θ₁ Θ₂ c d ≤
      flatTorusDist n Θ₁ Θ₂ c x + flatTorusDist n Θ₁ Θ₂ x d at htri
    have hsym : flatTorusDist n Θ₁ Θ₂ c x = flatTorusDist n Θ₁ Θ₂ x c := dist_comm _ _
    change flatTorusDist n Θ₁ Θ₂ x c < l / 2 at hx
    linarith

/-- The closed cells cover the entire torus; a nearest center exists because
the net is finite, not because a nearest-center property is postulated. -/
theorem FlatTorusNet.exists_mem_cell {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (x : FlatDiagonalTorus n Θ₁ Θ₂) :
    ∃ c ∈ N.centers, x ∈ N.cell c := by
  classical
  have hne : N.centers.Nonempty := by
    obtain ⟨c, hc, _⟩ := N.covers x
    exact ⟨c, hc⟩
  obtain ⟨c, hc, hmin⟩ := N.centers.exists_min_image
    (fun c => flatTorusDist n Θ₁ Θ₂ x c) hne
  exact ⟨c, hc, hmin⟩

/-- The half-scale balls about distinct centers are disjoint. No quotient
injectivity hypothesis is needed for this separation argument. -/
theorem FlatTorusNet.halfBalls_disjoint {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) {c d : FlatDiagonalTorus n Θ₁ Θ₂}
    (hc : c ∈ N.centers) (hd : d ∈ N.centers) (hcd : c ≠ d) :
    Disjoint (flatTorusBall n Θ₁ Θ₂ c (l / 2)) (flatTorusBall n Θ₁ Θ₂ d (l / 2)) := by
  rw [flatTorusBall_eq_dist, flatTorusBall_eq_dist]
  apply Set.disjoint_left.mpr
  intro x hx hd'
  change flatTorusDist n Θ₁ Θ₂ x c < l / 2 at hx
  change flatTorusDist n Θ₁ Θ₂ x d < l / 2 at hd'
  have hsep := N.separated c hc d hd hcd
  have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ c)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x) (orthonormalTorusEquiv n Θ₁ Θ₂ d)
  have hsym := dist_comm (orthonormalTorusEquiv n Θ₁ Θ₂ c)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x)
  change flatTorusDist n Θ₁ Θ₂ c d ≤
    flatTorusDist n Θ₁ Θ₂ c x + flatTorusDist n Θ₁ Θ₂ x d at htri
  change flatTorusDist n Θ₁ Θ₂ c x = flatTorusDist n Θ₁ Θ₂ x c at hsym
  linarith

/-- Centers of intersecting closed cells are at distance at most `2l`.
Consequently bounded local packing will give bounded adjacency (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.centers_dist_of_cells_meet {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) {c d : FlatDiagonalTorus n Θ₁ Θ₂}
    (h : (N.cell c ∩ N.cell d).Nonempty) : flatTorusDist n Θ₁ Θ₂ c d ≤ 2 * l := by
  obtain ⟨x, hxc, hxd⟩ := h
  have hc : flatTorusDist n Θ₁ Θ₂ x c ≤ l := N.cell_subset_closedBall c hxc
  have hd : flatTorusDist n Θ₁ Θ₂ x d ≤ l := N.cell_subset_closedBall d hxd
  have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ c)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x) (orthonormalTorusEquiv n Θ₁ Θ₂ d)
  have hsym := dist_comm (orthonormalTorusEquiv n Θ₁ Θ₂ c)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x)
  change flatTorusDist n Θ₁ Θ₂ c d ≤
    flatTorusDist n Θ₁ Θ₂ c x + flatTorusDist n Θ₁ Θ₂ x d at htri
  change flatTorusDist n Θ₁ Θ₂ c x = flatTorusDist n Θ₁ Θ₂ x c at hsym
  linarith

end TiltedIsing.Impl.Lozenge
