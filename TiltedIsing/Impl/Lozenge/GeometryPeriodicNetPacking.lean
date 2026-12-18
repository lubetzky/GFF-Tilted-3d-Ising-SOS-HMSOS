-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetArea

/-!
# Uniform adjacency bounds for flat-torus nets

Source: the proof of Lemma 3.9 [`lem:periodic-unions`]. Nearby quotient centers are
lifted into one Euclidean ball. Disjoint half-scale balls around these lifts
give a packing bound independent of all physical periods and of the scale.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- Euclidean packing estimate used for the adjacency bound in the proof of Lemma 3.9 [`lem:periodic-unions`].
The bound is independent of scale; no quotient geometry is assumed. -/
theorem geometryPlane_packing_le_49 (S : Finset GeometryPlane) (c : GeometryPlane)
    {l : ℝ} (hl : 0 < l)
    (hnear : ∀ x ∈ S, dist x c ≤ 3 * l)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l < dist x y) : S.card ≤ 49 := by
  have hdisj : Set.PairwiseDisjoint (S : Set GeometryPlane) (fun x => ball x (l / 2)) := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ S, ball x (l / 2)) ⊆ ball c (7 * l / 2) := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    have hx' := hnear x hx
    have hz' : dist z x < l / 2 := hzx
    have ht := dist_triangle z x c
    change dist z c < 7 * l / 2
    linarith
  have hv := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hv
  have hvol (p : GeometryPlane) (r : ℝ) (hr : 0 ≤ r) :
      volume (ball p r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    rw [EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]
  simp_rw [hvol _ (l / 2) (by positivity)] at hv
  rw [hvol _ (7 * l / 2) (by positivity)] at hv
  have hsmall : (l / 2) ^ 2 * Real.pi = l ^ 2 * Real.pi / 4 := by ring
  have hlarge : (7 * l / 2) ^ 2 * Real.pi = 49 * (l ^ 2 * Real.pi / 4) := by ring
  rw [hsmall, hlarge] at hv
  simp only [Finset.sum_const, nsmul_eq_mul] at hv
  have hk : 0 < l ^ 2 * Real.pi / 4 := by positivity
  have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hk.le, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 49 * (l ^ 2 * Real.pi / 4))] at hreal
  have hcard : (S.card : ℝ) ≤ 49 := (mul_le_mul_iff_left₀ hk).mp (by
    simpa only [mul_comm] using hreal)
  exact_mod_cast hcard

/-- A finite set of net centers at distance at most `2l` from any fixed torus
point contains at most 49 points. This includes every adjacent cell center. -/
theorem FlatTorusNet.nearby_centers_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (S : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (hS : S ⊆ N.centers)
    (c : FlatDiagonalTorus n Θ₁ Θ₂)
    (hnear : ∀ d ∈ S, flatTorusDist n Θ₁ Θ₂ d c ≤ 2 * l) : S.card ≤ 49 := by
  classical
  let p := flatCenterRepresentative c
  have hex : ∀ d ∈ S, ∃ x ∈ ball p (3 * l),
      orthonormalTorusProjection n Θ₁ Θ₂ x = d := by
    intro d hd
    have hball : d ∈ flatTorusBall n Θ₁ Θ₂ c (3 * l) := by
      rw [flatTorusBall_eq_dist]
      exact (hnear d hd).trans_lt (by linarith)
    rw [← flatCenterRepresentative_spec c, flatTorusBall_eq_orthonormalRegion,
      orthonormalTorusRegion_eq_image] at hball
    exact hball
  choose f hf hproj using hex
  let g : S → GeometryPlane := fun d => f d.val d.property
  let T := S.attach.image g
  have hg : Function.Injective g := by
    intro d e h
    apply Subtype.ext
    have hd := hproj d.val d.property
    have he := hproj e.val e.property
    exact hd.symm.trans ((congrArg (orthonormalTorusProjection n Θ₁ Θ₂) h).trans he)
  have hcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_attach]
  rw [← hcard]
  apply geometryPlane_packing_le_49 T p hl
  · intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hf d.val d.property).le
  · intro x hx y hy hxy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
    have hde : d.val ≠ e.val := by
      intro h
      exact hxy (congrArg g (Subtype.ext h))
    have hsep := N.separated d.val (hS d.property) e.val (hS e.property) hde
    have hdist := flatTorusDist_projection_le n Θ₁ Θ₂ (g d) (g e)
    rw [hproj d.val d.property, hproj e.val e.property] at hdist
    exact hsep.trans_le hdist

/-- The finite adjacency carrier of a closed Voronoi cell (the proof of Lemma 3.9 [`lem:periodic-unions`]).
It includes all boundary contacts; excluding the center removes its loop. -/
noncomputable def FlatTorusNet.adjacentCenters {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact N.centers.filter fun d => d ≠ c ∧ (N.cell c ∩ N.cell d).Nonempty

/-- Bounded adjacency for every flat net, independent of the systole. -/
theorem FlatTorusNet.adjacentCenters_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) : (N.adjacentCenters c).card ≤ 49 := by
  classical
  apply N.nearby_centers_card_le hl _ (Finset.filter_subset _ _) c
  intro d hd
  have hmeet := (Finset.mem_filter.mp hd).2.2
  have h := N.centers_dist_of_cells_meet hmeet
  simpa only [flatTorusDist, dist_comm] using h

end TiltedIsing.Impl.Lozenge
