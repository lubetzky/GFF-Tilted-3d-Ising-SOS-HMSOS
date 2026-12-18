-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryActualRealization
public import TiltedIsing.Impl.Sos.PlanarHistoryBulkCoefficient

/-! # Simultaneous realization of finite planar pattern families
§4.2 [`sec:sos-canonical`]. All members are projected into one common torus.
Their containing references may differ; neither references nor witnesses
are part of the counted pattern. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance finiteFamilyTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Intrinsic patterns are determined by their actual finite tile set. -/
theorem SosPlanarHistoryPattern.tiles_injective : Function.Injective SosPlanarHistoryPattern.tiles := by
  intro P Q he
  cases P
  cases Q
  cases he
  rfl

/-- Every source planar tile is black anchored and is an actual honeycomb edge. -/
theorem sosPlanarHistoryPattern_tile_data (P : SosPlanarHistoryPattern)
    (e : HexVertex × HexVertex) (he : e ∈ P.tiles) :
    e.1.2 = true ∧ honeycomb.Adj e.1 e.2 := by
  obtain ⟨φ, hφ⟩ := P.extendable
  obtain ⟨q, rfl⟩ := hφ he
  refine ⟨?_, plaquetteEdge_adj q.1.1 q.1.2⟩
  rcases q with ⟨⟨c, i⟩, hq⟩
  fin_cases i <;> rfl

/-- Tile projection is injective on a common centroid ball even if its
edges come from different containing tilings. Orientations are retained. -/
theorem sosPlanarHistoryFamily_projection_injective {n Θ₁ Θ₂ : ℕ+}
    (F : Finset SosPlanarHistoryPattern) (r : ℝ) (hr : 6*r < (n : ℝ))
    (hb : ∀ P ∈ F, ∀ e ∈ P.tiles, periodDistance true (triangleCenter e.1) 0 ≤ r) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (F.biUnion SosPlanarHistoryPattern.tiles : Set _) := by
  intro e he f hf hef
  obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp he
  obtain ⟨Q, hQ, hfQ⟩ := Finset.mem_biUnion.mp hf
  have hed := sosPlanarHistoryPattern_tile_data P e heP
  have hfd := sosPlanarHistoryPattern_tile_data Q f hfQ
  have hfirst : e.1 = f.1 := by
    apply quotientHex_injOn_centerBall 0 r hr (hb P hP e heP) (hb Q hQ f hfQ)
    simpa only [projectPeriodicTile, hed.1, hfd.1, ite_true] using congrArg Prod.fst hef
  have ho : edgeOrientation e.1 e.2 = edgeOrientation f.1 f.2 := congrArg Prod.snd hef
  have heblack : blackVertex e.1.1 = e.1 := Prod.ext rfl hed.1.symm
  obtain ⟨w, hw, hu⟩ := black_has_unique_neighbor_of_orientation e.1.1 (edgeOrientation e.1 e.2)
  apply Prod.ext hfirst
  apply (hu e.2 ?_).trans (hu f.2 ?_).symm
  · rw [heblack]
    exact ⟨hed.2, rfl⟩
  · rw [heblack, hfirst]
    exact ⟨hfd.2, by simpa only [hfirst] using ho.symm⟩

/-- Any finite family has a common arbitrarily large torus realization
and an injective family projection, with the literal three coefficient sums.
References may depend on the pattern, but the torus and projection do not. -/
theorem sosPlanarHistoryFiniteFamily_realization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (F : Finset SosPlanarHistoryPattern) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      Set.InjOn (fun P : SosPlanarHistoryPattern => P.tiles.image (projectPeriodicTile N N N)) (F : Set _) ∧
      ∀ P ∈ F, ∃ (ψ : PeriodicTorusSurface N N N) (hψ : IsMonotoneSurface ψ.1)
        (S : SosEnlargedCoefficientScales N N N β),
        (P.tiles.image (projectPeriodicTile N N N)).card = P.tiles.card ∧
        (sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S (P.tiles.image (projectPeriodicTile N N N)),
          sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S (P.tiles.image (projectPeriodicTile N N N)),
          sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S (P.tiles.image (projectPeriodicTile N N N))) =
          sosPlanarEnlargedParts β P := by
  have hreal (P : SosPlanarHistoryPattern) := planarHistory_literal_actualPeriodic_realization B
    (Classical.choose P.extendable) P.tiles (Classical.choose_spec P.extendable)
  let threshold := fun P : SosPlanarHistoryPattern => Classical.choose (hreal P)
  obtain ⟨r, hr, hb⟩ := planarHistory_finite_centroid_bound (F.biUnion SosPlanarHistoryPattern.tiles)
  refine ⟨max (F.sup threshold) (⌈6*r⌉₊+1), ?_⟩
  intro N hN
  have hrad : 6*r < (N : ℝ) := (Nat.le_ceil (6*r)).trans_lt (by
    exact_mod_cast (show ⌈6*r⌉₊ < (N : ℕ) from lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hN)))
  have hinj := sosPlanarHistoryFamily_projection_injective (n := N) (Θ₁ := N) (Θ₂ := N) F r hrad
    (fun P hP e he => (hb e (Finset.mem_biUnion.mpr ⟨P, hP, he⟩)).1)
  refine ⟨?_, ?_⟩
  · intro P hP Q hQ he
    apply SosPlanarHistoryPattern.tiles_injective
    change P.tiles.image (projectPeriodicTile N N N) = Q.tiles.image (projectPeriodicTile N N N) at he
    apply Finset.Subset.antisymm
    · intro e heP
      have hm : projectPeriodicTile N N N e ∈ Q.tiles.image (projectPeriodicTile N N N) := by
        rw [← he]; exact Finset.mem_image.mpr ⟨e, heP, rfl⟩
      obtain ⟨f, hfQ, hef⟩ := Finset.mem_image.mp hm
      have hef' := hinj (Finset.mem_biUnion.mpr ⟨Q, hQ, hfQ⟩) (Finset.mem_biUnion.mpr ⟨P, hP, heP⟩) hef
      exact hef' ▸ hfQ
    · intro e heQ
      have hm : projectPeriodicTile N N N e ∈ P.tiles.image (projectPeriodicTile N N N) := by
        rw [he]; exact Finset.mem_image.mpr ⟨e, heQ, rfl⟩
      obtain ⟨f, hfP, hef⟩ := Finset.mem_image.mp hm
      have hef' := hinj (Finset.mem_biUnion.mpr ⟨P, hP, hfP⟩) (Finset.mem_biUnion.mpr ⟨Q, hQ, heQ⟩) hef
      exact hef' ▸ hfP
  · intro P hP
    have hp : threshold P ≤ (N : ℕ) := (Finset.le_sup hP).trans ((le_max_left _ _).trans hN)
    obtain ⟨ψ, hψ, S, hc, hf, ht, hfat⟩ := Classical.choose_spec (hreal P) N hp
    exact ⟨ψ, hψ, S, hc, Prod.ext hf (Prod.ext ht hfat)⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `SosPlanarHistoryPattern.tiles_injective`

```lean
theorem SosPlanarHistoryPattern.tiles_injective: Function.Injective SosPlanarHistoryPattern.tiles
```

### `sosPlanarHistoryPattern_tile_data`

```lean
theorem sosPlanarHistoryPattern_tile_data (P: SosPlanarHistoryPattern)
 (e: HexVertex × HexVertex) (he: e ∈ P.tiles):
 e.1.2 = true ∧ honeycomb.Adj e.1 e.2
```

### `sosPlanarHistoryFamily_projection_injective`

```lean
theorem sosPlanarHistoryFamily_projection_injective {n Θ₁ Θ₂ : ℕ+}
 (F: Finset SosPlanarHistoryPattern) (r: ℝ) (hr: 6*r < (n: ℝ))
 (hb: ∀ P ∈ F, ∀ e ∈ P.tiles, periodDistance true (triangleCenter e.1) 0 ≤ r):
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (F.biUnion SosPlanarHistoryPattern.tiles: Set _)
```

### `sosPlanarHistoryFiniteFamily_realization`

```lean
theorem sosPlanarHistoryFiniteFamily_realization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (F: Finset SosPlanarHistoryPattern):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 Set.InjOn (fun P: SosPlanarHistoryPattern => P.tiles.image (projectPeriodicTile N N N)) (F: Set _) ∧
 ∀ P ∈ F, ∃ (ψ : PeriodicTorusSurface N N N) (hψ : IsMonotoneSurface ψ.1)
 (S: SosEnlargedCoefficientScales N N N β),
 (P.tiles.image (projectPeriodicTile N N N)).card = P.tiles.card ∧
 (sosEnlargedCoefficients (φ
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
