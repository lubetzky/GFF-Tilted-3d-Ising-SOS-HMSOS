-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFatnessLift
public import TiltedIsing.Impl.Sos.PlanarHistoryRootedFatFamily
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode

/-! # Literal planar SOS fat geometry
§4.2 [`sec:sos-canonical`]. A common large embedded realization transfers
the physical fatness assertion as well as the exact size. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology Set MeasureTheory Metric
open scoped Classical
noncomputable section
local instance planarFatQuotientEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance planarFatTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Projection of a finite actual honeycomb region is its entire torus region. -/
theorem sosPlanarPattern_region_projects (P : SosPlanarHistoryPattern) (n Θ₁ Θ₂ : ℕ+) :
    flatTorusProjection n Θ₁ Θ₂ '' coveredRegion (P.tiles : Set _) =
      torusCoveredRegion n Θ₁ Θ₂
        (periodicTilePattern n Θ₁ Θ₂ (P.tiles.image (projectPeriodicTile n Θ₁ Θ₂)) : Set _) := by
  have hedge : ∀ e ∈ P.tiles, honeycomb.Adj e.1 e.2 :=
    fun e he => (sosPlanarHistoryPattern_tile_data P e he).2
  have hedges : ∀ e ∈ periodicTilePattern n Θ₁ Θ₂ (P.tiles.image (projectPeriodicTile n Θ₁ Θ₂)),
      e ∈ (honeycombTorus n Θ₁ Θ₂).edgeSet := by
    intro e he
    rw [periodicTilePattern_project n Θ₁ Θ₂ P.tiles hedge] at he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact (quotientHoneycomb_adj_iff _ _ _).mpr ⟨f.1, f.2, rfl, rfl, hedge f hf⟩
  rw [← periodicCoveredSupportRegion_image,
    torusCoveredRegion_eq_supportRegion _ _ _ _ hedges, periodicTilePattern_support]
  congr 1
  exact (periodicPatternSupport_project n Θ₁ Θ₂ P.tiles hedge).symm

/-- A finite covered planar pattern has one finite centroid-ball bound,
including every boundary point of its closed lozenges. -/
theorem sosPlanarPattern_region_bound (P : SosPlanarHistoryPattern) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ coveredRegion (P.tiles : Set _), periodDistance true x 0 ≤ r := by
  obtain ⟨r, hr, hb⟩ := planarHistory_finite_centroid_bound P.tiles
  refine ⟨r+4, by linarith, ?_⟩
  intro x hx
  obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
  have hbound (v : HexVertex) (hv : x ∈ triangleRegion v)
      (hc : periodDistance true (triangleCenter v) 0 ≤ r) : periodDistance true x 0 ≤ r+4 := by
    have h₁ := triangleRegion_anchor_dist_le_two v hv
    have h₂ := triangleRegion_anchor_dist_le_two v (triangleCenter_mem_region v)
    change dist (diagonalEuclidean x) (diagonalEuclidean (latticePoint v.1)) ≤ 2 at h₁
    change dist (diagonalEuclidean (triangleCenter v)) (diagonalEuclidean (latticePoint v.1)) ≤ 2 at h₂
    rw [planarHistory_periodDistance_eq_dist] at hc ⊢
    have h₃ := dist_triangle (diagonalEuclidean x) (diagonalEuclidean (latticePoint v.1))
      (diagonalEuclidean (triangleCenter v))
    rw [dist_comm (diagonalEuclidean (latticePoint v.1))] at h₃
    linarith [dist_triangle (diagonalEuclidean x) (diagonalEuclidean (triangleCenter v)) (diagonalEuclidean 0)]
  rcases hx with hx | hx
  · exact hbound e.1 hx (hb e he).1
  · exact hbound e.2 hx (hb e he).2

/-- The planar source fatness and diverging minimum size, transferred by
actual embedded history realizations. Only mixed envelopes is conditional. -/
theorem sosPlanarEnlargedParts_fatGeometry_of_mixedEnvelopes (hMixed : SosMixedEnvelopesStatement) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β/2),
      ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : SosPlanarHistoryPattern), (sosPlanarEnlargedParts β P).2.2 ≠ 0 →
        2 * Real.sqrt β < (P.tiles.card : ℝ) ∧
        IsFat (coveredRegion (P.tiles : Set _)) ⟨η β, hη⟩ ⟨historyRadius β/2, hr⟩ := by
  obtain ⟨c, C, D, C₀, η, hc, hC, hD, hC₀, hηlim, hcount, hm⟩ := hMixed.2
  refine ⟨η, hηlim, ?_⟩
  filter_upwards [hm] with β hβ
  obtain ⟨hη, hr, hgeom, hent⟩ := hβ
  refine ⟨hη, hr, ?_⟩
  intro n Θ₁ Θ₂ B P hfat
  obtain ⟨N₀, hN₀⟩ := sosPlanarHistoryFiniteFamily_realization B {P}
  obtain ⟨r, hr0, hb⟩ := sosPlanarPattern_region_bound P
  let N : ℕ+ := ⟨max N₀ ⌈6*(r+historyRadius β/2)⌉₊ + 1, by omega⟩
  have hn₀ : N₀ ≤ (N : ℕ) := by dsimp [N]; omega
  have hn : 6*(r+historyRadius β/2) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈6*(r+historyRadius β/2)⌉₊ < (N : ℕ) by dsimp [N]; omega))
  obtain ⟨ψ, hψ, S, hcard, hparts⟩ := (hN₀ N hn₀).2 P (by simp)
  have hfat' : sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S
      (P.tiles.image (projectPeriodicTile N N N)) ≠ 0 := by
    intro hz
    exact hfat ((congrArg (fun p : ENNReal × ENNReal × ENNReal => p.2.2) hparts).symm.trans hz)
  have hg := ((hgeom N N N ψ hψ S).2 (P.tiles.image (projectPeriodicTile N N N))).2.2.2.2 hfat'
  refine ⟨by simpa only [hcard] using hg.1, ?_⟩
  have hW : MeasurableSet (coveredRegion (P.tiles : Set _)) := by
    apply IsCompact.measurableSet
    apply Finset.isCompact_biUnion
    intro e he
    exact (isCompact_triangleRegion e.1).union (isCompact_triangleRegion e.2)
  apply sosPlanarFatness_of_projection _ hW ⟨η β, hη⟩ ⟨historyRadius β/2, hr⟩ r hr0 hb hn
  rw [sosPlanarPattern_region_projects]
  exact hg.2

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosPlanarPattern_region_projects`

```lean
theorem sosPlanarPattern_region_projects (P: SosPlanarHistoryPattern) (n Θ₁ Θ₂ : ℕ+):
 flatTorusProjection n Θ₁ Θ₂ '' coveredRegion (P.tiles: Set _) =
 torusCoveredRegion n Θ₁ Θ₂
 (periodicTilePattern n Θ₁ Θ₂ (P.tiles.image (projectPeriodicTile n Θ₁ Θ₂)): Set _)
```

### `sosPlanarPattern_region_bound`

```lean
theorem sosPlanarPattern_region_bound (P: SosPlanarHistoryPattern):
 ∃ r: ℝ, 0 ≤ r ∧ ∀ x ∈ coveredRegion (P.tiles: Set _), periodDistance true x 0 ≤ r
```

### `sosPlanarEnlargedParts_fatGeometry_of_mixedEnvelopes`

```lean
theorem sosPlanarEnlargedParts_fatGeometry_of_mixedEnvelopes (hMixed: SosMixedEnvelopesStatement):
 ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr: 0 < historyRadius β/2),
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: SosPlanarHistoryPattern), (sosPlanarEnlargedParts β P).2.2 ≠ 0 →
 2 * Real.sqrt β < (P.tiles.card: ℝ) ∧
 IsFat (coveredRegion (P.tiles: Set _)) ⟨η β, hη⟩ ⟨historyRadius β/2, hr⟩
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
