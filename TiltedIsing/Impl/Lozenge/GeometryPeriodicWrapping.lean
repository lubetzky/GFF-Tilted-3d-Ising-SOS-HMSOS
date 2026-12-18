-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicCellBounds
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentation
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicRegions
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonzero lifted displacement forces large torus diameter

This is the metric/topological step of the proof of Proposition 3.10 [`prop:periodic-witness`]. A path whose
endpoints differ by a nonzero period reaches the sphere of radius λ/2.
That sphere has exactly the same distance from the initial point after
projection, by the shortest-period inequality. This proves the source's
weaker λ/4 bound without assuming a contractibility theorem.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric

noncomputable section

/-- Covering-plane distances up to half the systole agree with flat torus
distances (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem flatTorusDist_projection_eq_of_small (n Θ₁ Θ₂ : ℕ+)
    (x y : GeometryPlane) (hsmall : 2 * dist x y ≤ flatTorusSystole n Θ₁ Θ₂) :
    flatTorusDist n Θ₁ Θ₂ (orthonormalTorusProjection n Θ₁ Θ₂ x)
      (orthonormalTorusProjection n Θ₁ Θ₂ y) = dist x y := by
  apply le_antisymm (flatTorusDist_projection_le n Θ₁ Θ₂ x y)
  simp only [flatTorusDist, orthonormalTorusProjection, AddEquiv.apply_symm_apply]
  simp only [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  apply QuotientAddGroup.le_norm_iff.mpr
  intro z hz
  have hperiod : z - (x - y) ∈ orthonormalPeriodLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hz
  by_cases he : z - (x - y) = 0
  · have hz' : z = x - y := sub_eq_zero.mp he
    simp [hz', dist_eq_norm]
  · have hsys := flatTorusSystole_le_norm_period n Θ₁ Θ₂ hperiod he
    have hn := norm_sub_le z (x - y)
    simp only [dist_eq_norm] at hsmall ⊢
    linarith

/-- A nonzero-period path in the cover has projected diameter at least λ/2,
and hence at least λ/4 as used in the proof of Proposition 3.10 [`prop:periodic-witness`]. The path is an actual
path inside A, not a diameter lower bound added as a premise. -/
theorem torusDiameter_lower_of_nonzero_lift (n Θ₁ Θ₂ : ℕ+)
    (A : Set GeometryPlane) {x γ : GeometryPlane}
    (hγ : γ ∈ orthonormalPeriodLattice n Θ₁ Θ₂) (hne : γ ≠ 0)
    (hpath : JoinedIn A x (x + γ)) :
    flatTorusSystole n Θ₁ Θ₂ / 2 ≤
      diam ((QuotientAddGroup.mk : GeometryPlane →
        GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) '' A) := by
  let p := hpath.somePath
  let f : unitInterval → ℝ := fun t => ‖p t - x‖
  have hf : Continuous f := (p.continuous.sub continuous_const).norm
  have h0 : f 0 = 0 := by simp [f, p]
  have h1 : flatTorusSystole n Θ₁ Θ₂ ≤ f 1 := by
    simpa [f, p] using flatTorusSystole_le_norm_period n Θ₁ Θ₂ hγ hne
  have hpos := flatTorusSystole_pos n Θ₁ Θ₂
  have hmid : flatTorusSystole n Θ₁ Θ₂ / 2 ∈ Icc (f 0) (f 1) := by
    rw [h0]; constructor <;> linarith
  have hiv := isPreconnected_univ.intermediate_value
    (show (0 : unitInterval) ∈ (Set.univ : Set unitInterval) from Set.mem_univ _)
    (show (1 : unitInterval) ∈ (Set.univ : Set unitInterval) from Set.mem_univ _)
    hf.continuousOn hmid
  obtain ⟨t, _, ht⟩ := hiv
  have hdist : dist (p t) x = flatTorusSystole n Θ₁ Θ₂ / 2 := by
    simpa only [f, dist_eq_norm] using ht
  have heq := flatTorusDist_projection_eq_of_small n Θ₁ Θ₂ (p t) x (by rw [hdist]; linarith)
  have hbounded : Bornology.IsBounded
      ((QuotientAddGroup.mk : GeometryPlane →
        GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) '' A) :=
    (isCompact_orthonormalTorus_univ n Θ₁ Θ₂).isBounded.subset (Set.subset_univ _)
  have hd := dist_le_diam_of_mem hbounded
    (show (QuotientAddGroup.mk (p t) : GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) ∈
      QuotientAddGroup.mk '' A from ⟨p t, hpath.somePath_mem t, rfl⟩)
    (show (QuotientAddGroup.mk x : GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) ∈
      QuotientAddGroup.mk '' A from ⟨x, hpath.source_mem, rfl⟩)
  have hdist' : dist (QuotientAddGroup.mk (p t) : GeometryPlane ⧸
      orthonormalPeriodLattice n Θ₁ Θ₂) (QuotientAddGroup.mk x) =
      flatTorusSystole n Θ₁ Θ₂ / 2 := by
    simpa only [flatTorusDist, orthonormalTorusProjection, AddEquiv.apply_symm_apply]
      using heq.trans hdist
  rwa [hdist'] at hd

end
end TiltedIsing.Impl.Lozenge
