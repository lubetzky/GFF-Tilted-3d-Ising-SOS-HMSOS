-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicEnumeration

/-!
# Periodic class regions and the net diameter estimate

The proof of Proposition 3.10 [`prop:periodic-witness`] uses the actual class-union supports and their connected
anchor region, with no restriction to a cut-open lift.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

noncomputable section

/-- Net cell count for the region of a geometric source presentation.
The size and remainder budgets are derived, rather than assumed
(the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicSixUnionPresentation.occupiedCells_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ l : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) :
    l ^ 2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport p.tiles))).card : ℝ) ≤ 2000 * s := by
  classical
  have hsize (i : Fin 6) :
      ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ) ≤ 2 * s := by
    have hh := Finset.card_le_card (p.subsets.1 i)
    rw [p.size_eq] at hh
    rw [TorusPatterns.lozengePatternSupport_card _
      (periodicLozengeMatching_mono (p.subsets.1 i) p.matching)]
    exact_mod_cast Nat.mul_le_mul_left 2 hh
  have hc := N.sixClassCells_bound_of_triangle_budgets hl hsys hR hδ hδl
    (Nat.cast_nonneg s) p.tiling p.perfect p.centers
    (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
    (TorusPatterns.lozengePatternSupport p.remainder) p.closure_eq hsize p.support_budgets.2
  rw [N.sixClassCells_eq_unionRegion, ← periodicSixUnionSupports_union, ← p.union_eq] at hc
  exact hc

/-- The occupied-cell graph is connected and bounds every pair in the
source region. No connectedness premise on a net animal is added
(the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicSixUnionPresentation.pair_dist_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ l : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1)
    {x y : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles))
    (hy : y ∈ quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles)) :
    flatTorusDist n Θ₁ Θ₂ x y ≤ 4000 * s / l := by
  have hlpos : 0 < l := by linarith
  have hc := p.occupiedCells_bound N hl hsys hR hδ hδl
  have hd := N.pair_dist_le_occupiedCells hlpos.le _
    (quotientAnchorRegion_connected n Θ₁ Θ₂ _ p.connected) hx hy
  apply (le_div_iff₀ hlpos).mpr
  have hh := mul_le_mul_of_nonneg_right hd hlpos.le
  nlinarith


/-- At scale `R/64`, the geometric cell count gives the area–diameter
bound for every sufficiently large radius. This helper retains the
explicit threshold until the bounded-radius case is assembled. -/
theorem PeriodicSixUnionPresentation.large_radius_pair_dist_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (hR : 128 ≤ R) (hsys : R ≤ flatTorusSystole n Θ₁ Θ₂)
    (hδ : 0 ≤ δ) (hδR : δ * R ^ 2 ≤ 1)
    {x y : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles))
    (hy : y ∈ quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles)) :
    R * flatTorusDist n Θ₁ Θ₂ x y ≤ 256000 * s := by
  have hRpos : 0 < R := by linarith
  obtain ⟨N⟩ := exists_flatTorusNet n Θ₁ Θ₂ (show 0 < R / 64 by positivity)
  have hδl : δ * (R / 64) ^ 2 ≤ 1 := by nlinarith
  have hd := p.pair_dist_bound N (by linarith) (by linarith) (by linarith) hδ hδl hx hy
  have hd' : flatTorusDist n Θ₁ Θ₂ x y ≤ 256000 * s / R := by
    convert hd using 1 <;> ring
  have hh := (le_div_iff₀ hRpos).mp hd'
  nlinarith


/-- Along a quotient honeycomb path, Euclidean endpoint distance is
bounded by the number of edges, even when the path winds. -/
theorem quotientAnchor_walk_dist_le {n Θ₁ Θ₂ : ℕ+}
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    {a b : V} (w : ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).Walk a b) :
    flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ a.val)
      (quotientTriangleAnchor n Θ₁ Θ₂ b.val) ≤ w.length := by
  induction w with
  | nil => simp [flatTorusDist]
  | @cons a b c h w ih =>
    have hab := quotientHoneycomb_adj_anchor_dist_le_one n Θ₁ Θ₂ h
    change flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ a.val)
      (quotientTriangleAnchor n Θ₁ Θ₂ b.val) ≤ 1 at hab
    have ht := dist_triangle
      (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ a.val))
      (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ b.val))
      (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ c.val))
    change flatTorusDist n Θ₁ Θ₂ _ _ ≤
      flatTorusDist n Θ₁ Θ₂ _ _ + flatTorusDist n Θ₁ Θ₂ _ _ at ht
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- A connected finite support gives a uniform bounded-radius estimate
for its actual anchor region. -/
theorem quotientAnchorRegion_pair_dist_le {n Θ₁ Θ₂ : ℕ+}
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hV : ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).Connected)
    {x y : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ quotientAnchorRegion n Θ₁ Θ₂ V)
    (hy : y ∈ quotientAnchorRegion n Θ₁ Θ₂ V) :
    flatTorusDist n Θ₁ Θ₂ x y ≤ V.card + 3 := by
  classical
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
  rw [flatTorusBall_eq_dist] at hxa hyb
  change flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ a) < 2 at hxa
  change flatTorusDist n Θ₁ Θ₂ y (quotientTriangleAnchor n Θ₁ Θ₂ b) < 2 at hyb
  obtain ⟨w, hw⟩ := hV.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  have hlen : w.length + 1 ≤ V.card := by
    have hh := hw.length_lt
    have hh' : w.length < V.card := by simpa using hh
    omega
  have hd := quotientAnchor_walk_dist_le V w
  have ht₁ := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ x)
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ a))
    (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  have ht₂ := dist_triangle
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ a))
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ b))
    (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  have hsym := dist_comm (orthonormalTorusEquiv n Θ₁ Θ₂ y)
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ b))
  change flatTorusDist n Θ₁ Θ₂ _ _ ≤ flatTorusDist n Θ₁ Θ₂ _ _ +
    flatTorusDist n Θ₁ Θ₂ _ _ at ht₁ ht₂
  change flatTorusDist n Θ₁ Θ₂ _ _ = flatTorusDist n Θ₁ Θ₂ _ _ at hsym
  have hlenR : (w.length : ℝ) + 1 ≤ V.card := by exact_mod_cast hlen
  linarith

/-- The complete radius range of the area–diameter inequality for a
geometric periodic class union. Its anchor region contains its covered
triangles, so this also controls its geometric diameter (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicSixUnionPresentation.radius_mul_pair_dist_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ+}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (hR : 2 ≤ R) (hsys : R ≤ flatTorusSystole n Θ₁ Θ₂)
    (hδ : 0 ≤ δ) (hδR : δ * R ^ 2 ≤ 1)
    {x y : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles))
    (hy : y ∈ quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles)) :
    R * flatTorusDist n Θ₁ Θ₂ x y ≤ 256000 * s := by
  by_cases hlarge : 128 ≤ R
  · exact p.large_radius_pair_dist_bound hlarge hsys hδ hδR hx hy
  · have hd := quotientAnchorRegion_pair_dist_le _ p.connected hx hy
    rw [TorusPatterns.lozengePatternSupport_card _ p.matching, p.size_eq] at hd
    have hs : (1 : ℝ) ≤ s := by exact_mod_cast s.pos
    have hsmall : R ≤ 128 := by linarith
    have hrpos : 0 ≤ R := by linarith
    have hh := mul_le_mul_of_nonneg_left hd hrpos
    push_cast at hh
    have hbase : R * (2 * (s : ℝ) + 3) ≤ 128 * (2 * s + 3) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    nlinarith


/-- Elementary triangles lie strictly inside the radius-two anchor ball. -/
theorem triangleRegion_anchor_dist_lt_two (v : HexVertex) {x : DiagonalPoint}
    (hx : x ∈ triangleRegion v) :
    dist (diagonalEuclidean x) (diagonalEuclidean (latticePoint v.1)) < 2 := by
  have h := triangleRegion_subset_square v hx
  have h₁ : 0 ≤ x.1 - (latticePoint v.1).1 ∧ x.1 - (latticePoint v.1).1 ≤ 1 := by
    have hlow := h.1.1
    have hhigh := h.2.1
    change x.1 ≤ (latticePoint v.1).1 + 1 at hhigh
    constructor <;> linarith
  have h₂ : 0 ≤ x.2 - (latticePoint v.1).2 ∧ x.2 - (latticePoint v.1).2 ≤ 1 := by
    have hlow := h.1.2
    have hhigh := h.2.2
    change x.2 ≤ (latticePoint v.1).2 + 1 at hhigh
    constructor <;> linarith
  have hsq := diagonalEuclidean_dist_sq x (latticePoint v.1)
  dsimp only [triangularDistanceSq] at hsq
  have hs₁ : (x.1 - (latticePoint v.1).1) ^ 2 ≤ 1 := by nlinarith
  have hs₂ : (x.2 - (latticePoint v.1).2) ^ 2 ≤ 1 := by nlinarith
  have hprod := mul_nonneg h₁.1 h₂.1
  nlinarith [dist_nonneg (x := diagonalEuclidean x)
    (y := diagonalEuclidean (latticePoint v.1))]


/-- The closed-triangle covered region of a quotient support, using all
lifts, so it is independent of a fundamental domain (§3.1.2 [`sec:fattening`]; Proposition 3.10 [`prop:periodic-witness`]). Lozenge regions are the unions of their two triangles. -/
def periodicCoveredSupportRegion (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  ⋃ u : HexVertex, ⋃ (_ : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈ V),
    flatTorusProjection n Θ₁ Θ₂ '' triangleRegion u

/-- The literal covered triangles lie in the connected anchor region. -/
theorem periodicCoveredSupportRegion_subset_anchorRegion (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    periodicCoveredSupportRegion n Θ₁ Θ₂ V ⊆ quotientAnchorRegion n Θ₁ Θ₂ V := by
  rintro x hx
  obtain ⟨u, hu, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hx
  apply Set.mem_iUnion₂.mpr
  refine ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) u, hu, ?_⟩
  rw [flatTorusBall_eq_dist]
  change flatTorusDist n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ z)
    (quotientTriangleAnchor n Θ₁ Θ₂ (quotientHex (diagonalLattice n Θ₁ Θ₂) u)) < 2
  have hp := flatTorusDist_projection_le n Θ₁ Θ₂
    (diagonalEuclideanEquiv z) (diagonalEuclideanEquiv (latticePoint u.1))
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean] at hp
  have ha : quotientTriangleAnchor n Θ₁ Θ₂ (quotientHex (diagonalLattice n Θ₁ Θ₂) u) =
      flatTorusProjection n Θ₁ Θ₂ (latticePoint u.1) := by
    exact quotientTriangleAnchor_projection n Θ₁ Θ₂ u
  rw [ha]
  exact hp.trans_lt (triangleRegion_anchor_dist_lt_two u hz)

/-- Geometric diameter in the flat metric, computed in the orthonormal
quotient rather than the coordinate-product metric (Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicCoveredDiameter (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) : ℝ :=
  Metric.diam (orthonormalTorusEquiv n Θ₁ Θ₂ '' periodicCoveredSupportRegion n Θ₁ Θ₂ V)

/-- The geometric area–diameter inequality for an actual periodic
class-union presentation. The diameter uses its covered triangles,
not just the discrete vertices (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicSixUnionPresentation.covered_diameter_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ+}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (hR : 2 ≤ R) (hsys : R ≤ flatTorusSystole n Θ₁ Θ₂)
    (hδ : 0 ≤ δ) (hδR : δ * R ^ 2 ≤ 1) :
    R * periodicCoveredDiameter n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles) ≤
      256000 * s := by
  have hRpos : 0 < R := by linarith
  have hd : periodicCoveredDiameter n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles) ≤
      256000 * s / R := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hs := periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport p.tiles)
    have hh := p.radius_mul_pair_dist_bound hR hsys hδ hδR (hs hx) (hs hy)
    change flatTorusDist n Θ₁ Θ₂ x y ≤ _
    apply (le_div_iff₀ hRpos).mpr
    nlinarith
  have hh := (le_div_iff₀ hRpos).mp hd
  nlinarith

end

end TiltedIsing.Impl.Lozenge
