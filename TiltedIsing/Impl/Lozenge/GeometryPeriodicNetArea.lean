-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNet
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicCycles

/-!
# Embedded ball area and net-cell area

The area lower bound for maximal-net Voronoi cells in
the proof of Lemma 3.9 [`lem:periodic-unions`]. Area is the existing `flatTorusArea`,
including its fixed normalization, rather than area of an infinite lift.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- The fixed chart-area normalization is strictly positive. -/
theorem diagonalAreaFactor_pos : 0 < diagonalAreaFactor := by
  unfold diagonalAreaFactor
  apply ENNReal.mul_pos_iff.mpr
  constructor
  · apply ENNReal.ofReal_pos.mpr
    positivity
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (volume.map diagonalEuclideanEquiv) (volume : Measure GeometryPlane)

/-- The chart-area normalization is finite. -/
theorem diagonalAreaFactor_ne_top : diagonalAreaFactor ≠ ⊤ := by
  unfold diagonalAreaFactor
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

/-- Absolute lower area coefficient for flat-net Voronoi cells. It depends
only on the fixed chart normalization, not on a torus or its net (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def periodicNetAreaConstant : ℝ := diagonalAreaFactor.toReal * Real.pi / 4

theorem periodicNetAreaConstant_pos : 0 < periodicNetAreaConstant := by
  have hf : 0 < diagonalAreaFactor.toReal :=
    ENNReal.toReal_pos diagonalAreaFactor_pos.ne' diagonalAreaFactor_ne_top
  unfold periodicNetAreaConstant
  positivity

/-- The actual systole bounds every nonzero period in the orthonormal cover. -/
theorem flatTorusSystole_le_norm_period (n Θ₁ Θ₂ : ℕ+) {v : GeometryPlane}
    (hv : v ∈ orthonormalPeriodLattice n Θ₁ Θ₂) (hne : v ≠ 0) :
    flatTorusSystole n Θ₁ Θ₂ ≤ ‖v‖ := by
  obtain ⟨p, ⟨d, hd, rfl⟩, rfl⟩ := hv
  have hdne : d ≠ 0 := by
    intro h
    subst d
    apply hne
    change diagonalEuclideanEquiv (realHex (0 : HexCoord)) = 0
    rw [show realHex (0 : HexCoord) = 0 by simp [realHex], map_zero]
  have h := flatTorusSystole_le_period n Θ₁ Θ₂ hd hdne
  rw [periodDistance_eq_orthonormal_dist] at h
  change flatTorusSystole n Θ₁ Θ₂ ≤ ‖diagonalEuclideanEquiv (realHex d)‖
  simpa only [map_zero, dist_zero_right] using h

/-- An open ball of diameter at most the shortest period projects injectively.
The equality endpoint is allowed because the ball is open. -/
theorem orthonormalTorusProjection_ball_injOn (n Θ₁ Θ₂ : ℕ+)
    (c : GeometryPlane) {r : ℝ} (hr : 2 * r ≤ flatTorusSystole n Θ₁ Θ₂) :
    Set.InjOn (QuotientAddGroup.mk : GeometryPlane →
      GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) (ball c r) := by
  intro x hx y hy hxy
  by_contra hne
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  have hperiod := flatTorusSystole_le_norm_period n Θ₁ Θ₂ hp (sub_ne_zero.mpr hne)
  have htri := dist_triangle x c y
  have hdist : ‖x - y‖ < 2 * r := by
    rw [← dist_eq_norm]
    have hx' : dist x c < r := hx
    have hy' : dist y c < r := hy
    rw [dist_comm c y] at htri
    linarith
  linarith

/-- Exact area of every embedded flat ball in the normalization. -/
theorem flatTorusArea_ball (n Θ₁ Θ₂ : ℕ+)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : 2 * r ≤ flatTorusSystole n Θ₁ Θ₂) :
    flatTorusArea n Θ₁ Θ₂ (flatTorusBall n Θ₁ Θ₂ c r) =
      diagonalAreaFactor * ENNReal.ofReal (r ^ 2 * Real.pi) := by
  let p := flatCenterRepresentative c
  rw [← flatCenterRepresentative_spec c, flatTorusBall_eq_orthonormalRegion,
    flatTorusArea_orthonormalTorusRegion]
  rw [periodicAreaIn_eq_of_injective_of_fundamentalDomain _ _ _
    (orthonormalPeriodDomain_fundamentalDomain n Θ₁ Θ₂) measurableSet_ball
    (orthonormalTorusProjection_ball_injOn n Θ₁ Θ₂ p hr)]
  rw [EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (sq_nonneg r)]

/-- Each net cell has area at least a fixed multiple of `l²`, uniformly in
the physical torus, whenever `l ≤ λ` (the proof of Lemma 3.9 [`lem:periodic-unions`]). The factor is the
same fixed chart normalization used by the torus area. -/
theorem FlatTorusNet.cell_area_lower {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl0 : 0 ≤ l)
    (hl : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) (hc : c ∈ N.centers) :
    diagonalAreaFactor * ENNReal.ofReal (l ^ 2 * Real.pi / 4) ≤
      flatTorusArea n Θ₁ Θ₂ (N.cell c) := by
  have harea := flatTorusArea_ball n Θ₁ Θ₂ c (r := l / 2) (by positivity) (by linarith)
  have heq : (l / 2) ^ 2 * Real.pi = l ^ 2 * Real.pi / 4 := by ring
  rw [heq] at harea
  rw [← harea]
  exact flatTorusArea_mono n Θ₁ Θ₂ (N.ball_subset_cell c hc)

/-- The lower area bound in the usual `c l²` form, with an absolute positive
coefficient and the source's area convention. -/
theorem FlatTorusNet.cell_area_lower_real {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl0 : 0 ≤ l)
    (hl : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) (hc : c ∈ N.centers) :
    ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      flatTorusArea n Θ₁ Θ₂ (N.cell c) := by
  have heq : periodicNetAreaConstant * l ^ 2 =
      diagonalAreaFactor.toReal * (l ^ 2 * Real.pi / 4) := by
    unfold periodicNetAreaConstant
    ring
  rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal diagonalAreaFactor_ne_top]
  exact N.cell_area_lower hl0 hl c hc

end TiltedIsing.Impl.Lozenge
