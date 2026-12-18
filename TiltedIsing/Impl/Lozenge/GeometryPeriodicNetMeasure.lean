-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetCount

/-!
# Area budgets for occupied net cells

The cell-count step in the proof of Proposition 3.10 [`prop:periodic-witness`]. We pack
disjoint half-scale balls around occupied-cell centers into a neighborhood
of the region. Thus no unproved null-boundary assertion about Voronoi ties
is needed to add the areas.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- Flat balls are open in the existing quotient topology. -/
theorem isOpen_flatTorusBall (n Θ₁ Θ₂ : ℕ+)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ) : IsOpen (flatTorusBall n Θ₁ Θ₂ c r) := by
  rw [flatTorusBall_eq_dist]
  exact isOpen_lt ((continuous_orthonormalTorusEquiv n Θ₁ Θ₂).dist continuous_const)
    continuous_const

/-- The already proved flat thickening has the usual metric-neighborhood
description, including its empty value at nonpositive radius. -/
theorem mem_flatTorusThickening_iff (n Θ₁ Θ₂ : ℕ+)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (t : ℝ)
    (z : FlatDiagonalTorus n Θ₁ Θ₂) :
    z ∈ flatTorusThickening n Θ₁ Θ₂ W t ↔
      ∃ x ∈ W, flatTorusDist n Θ₁ Θ₂ z x < t := by
  rw [flatTorusThickening, orthonormalTorusRegion_eq_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, huv⟩ := Metric.mem_thickening_iff.mp hu
    rw [orthonormalTorusLift_eq_preimage] at hv
    exact ⟨orthonormalTorusProjection n Θ₁ Θ₂ v, hv,
      (flatTorusDist_projection_le n Θ₁ Θ₂ u v).trans_lt huv⟩
  · rintro ⟨x, hx, hzx⟩
    have hball : z ∈ flatTorusBall n Θ₁ Θ₂ x t := by
      rwa [flatTorusBall_eq_dist]
    rw [← flatCenterRepresentative_spec x, flatTorusBall_eq_orthonormalRegion,
      orthonormalTorusRegion_eq_image] at hball
    obtain ⟨u, hu, hproj⟩ := hball
    refine ⟨u, ?_, hproj⟩
    apply Metric.mem_thickening_iff.mpr
    refine ⟨flatCenterRepresentative x, ?_, hu⟩
    rw [orthonormalTorusLift_eq_preimage]
    change orthonormalTorusProjection n Θ₁ Θ₂ (flatCenterRepresentative x) ∈ W
    rwa [flatCenterRepresentative_spec]

/-- Finite additivity of the quotient-area convention, for disjoint
regions whose lifts are measurable. -/
theorem flatTorusArea_biUnion_finset (n Θ₁ Θ₂ : ℕ+) {ι : Type*}
    (I : Finset ι) (A : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hdisj : Set.PairwiseDisjoint (I : Set ι) A)
    (hA : ∀ i ∈ I, MeasurableSet ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A i)) :
    flatTorusArea n Θ₁ Θ₂ (⋃ i ∈ I, A i) = ∑ i ∈ I, flatTorusArea n Θ₁ Θ₂ (A i) := by
  let F := periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1, 0))
    (diagonalPeriods n Θ₁ Θ₂ (0, 1))
  have hF : MeasurableSet F := by
    rw [show F = parallelepiped (realDiagonalPeriodBasis n Θ₁ Θ₂) from
      periodParallelogram_eq_parallelepiped n Θ₁ Θ₂]
    exact (realDiagonalPeriodBasis n Θ₁ Θ₂).parallelepiped.isCompact.isClosed.measurableSet
  have hdisj' : Set.PairwiseDisjoint (I : Set ι)
      (fun i => F ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' A i) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hdisj hi hj hij) hx.2 hy.2
  unfold flatTorusArea diagonalArea
  simp only [Set.preimage_iUnion, Set.inter_iUnion]
  rw [measure_biUnion_finset hdisj' (fun i hi => hF.inter (hA i hi))]
  rw [Finset.mul_sum]

/-- Half-scale balls about centers of occupied cells lie in the open
`2l`-neighborhood of the region (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem FlatTorusNet.occupied_halfBalls_subset {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    (⋃ c ∈ N.occupiedCells W, flatTorusBall n Θ₁ Θ₂ c (l / 2)) ⊆
      flatTorusThickening n Θ₁ Θ₂ W (2 * l) := by
  classical
  intro z hz
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨x, hxW, hxc⟩ := (Finset.mem_filter.mp hc).2
  have hxc' : flatTorusDist n Θ₁ Θ₂ x c ≤ l := N.cell_subset_closedBall c hxc
  rw [flatTorusBall_eq_dist] at hzc
  apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ W (2 * l) z).mpr
  refine ⟨x, hxW, ?_⟩
  have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ z)
    (orthonormalTorusEquiv n Θ₁ Θ₂ c) (orthonormalTorusEquiv n Θ₁ Θ₂ x)
  have hsym := dist_comm (orthonormalTorusEquiv n Θ₁ Θ₂ c)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x)
  change flatTorusDist n Θ₁ Θ₂ z c < l / 2 at hzc
  change flatTorusDist n Θ₁ Θ₂ z x ≤
    flatTorusDist n Θ₁ Θ₂ z c + flatTorusDist n Θ₁ Θ₂ c x at htri
  change flatTorusDist n Θ₁ Θ₂ c x = flatTorusDist n Θ₁ Θ₂ x c at hsym
  linarith

/-- The number of cells meeting a region costs at least `c l²` area per cell
inside its `2l`-neighborhood. It is the packing form of the occupied-cell
estimate used in the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem FlatTorusNet.occupiedCells_area_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    (N.occupiedCells W).card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ W (2 * l)) := by
  classical
  letI : MeasurableSpace (FlatDiagonalTorus n Θ₁ Θ₂) := borel _
  letI : BorelSpace (FlatDiagonalTorus n Θ₁ Θ₂) := ⟨rfl⟩
  let I := N.occupiedCells W
  have hdisj : Set.PairwiseDisjoint (I : Set (FlatDiagonalTorus n Θ₁ Θ₂))
      (fun c => flatTorusBall n Θ₁ Θ₂ c (l / 2)) := by
    intro c hc d hd hcd
    exact N.halfBalls_disjoint (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 hcd
  have hm : ∀ c ∈ I,
      MeasurableSet ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
        flatTorusBall n Θ₁ Θ₂ c (l / 2)) := by
    intro c _
    exact (isOpen_flatTorusBall n Θ₁ Θ₂ c (l / 2)).measurableSet.preimage
      (continuous_quotient_mk' : Continuous (flatTorusProjection n Θ₁ Θ₂)).measurable
  have hball (c : FlatDiagonalTorus n Θ₁ Θ₂) :
      flatTorusArea n Θ₁ Θ₂ (flatTorusBall n Θ₁ Θ₂ c (l / 2)) =
        ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) := by
    rw [flatTorusArea_ball n Θ₁ Θ₂ c (by positivity) (by linarith)]
    have heq : periodicNetAreaConstant * l ^ 2 =
        diagonalAreaFactor.toReal * ((l / 2) ^ 2 * Real.pi) := by
      unfold periodicNetAreaConstant
      ring
    rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal diagonalAreaFactor_ne_top]
  have h := flatTorusArea_mono n Θ₁ Θ₂ (N.occupied_halfBalls_subset hl W)
  rw [flatTorusArea_biUnion_finset n Θ₁ Θ₂ I _ hdisj hm] at h
  simpa only [hball, Finset.sum_const, nsmul_eq_mul, I] using h

end TiltedIsing.Impl.Lozenge
