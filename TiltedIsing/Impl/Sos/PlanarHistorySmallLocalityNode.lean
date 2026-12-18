-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCompactComparison

/-! # Confinement and agreement of small SOS coefficients

Lemma 4.13 [`lem:sos-small-locality`], with the standing
size threshold. The planar confinement assertion is the actual outer
sandwich theorem; the coefficient assertion uses literal complete finite
history sums and the actual inverse copying/lifting construction.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistorySmallLocalityNodeTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Lemma 4.13 [`lem:sos-small-locality`]: every compatible outer
family is confined to the uniformly enlarged physical pattern box and
has the source diameter bound. Uniformly over a compact positive slope
range, every sufficiently small periodic connected pattern has a connected
embedded planar lift with exactly the same literal full/thin/fat history
coefficients, with the size quantifier ordered according to the source. -/
theorem sosSmallLocality_node (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    (∀ {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
      (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
      (hA : PlanarOuterFamilySeparated A),
      (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) →
      let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
      (∀ c, H c ≠ φ c → InEnlargedPlanarPatternBox P 2 c) ∧
      (∀ c i, IsSurfacePlaquette H c i → ¬ IsSurfacePlaquette φ c i → InEnlargedPlanarPatternBox P 3 c) ∧
      PlanarOuterPatternDiameterBound P H) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      n₀ ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        HasFlatDiameter n Θ₁ Θ₂
          (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
        ∃ Q : SosPlanarHistoryPattern,
          Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles : Set _) ∧
          (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
            sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
            sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) = sosPlanarEnlargedParts β Q := by
  exact ⟨fun P A hA hfoot => sosSmallLocality_outerConfinement P A hA hfoot,
    sosSmallLocality_periodicCoefficientAgreement K hK⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySmallLocalityNode

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosSmallLocality_node`

```lean
theorem sosSmallLocality_node (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 (∀ {φ : Cube → Bool} (P: PlanarSurfacePattern φ)
 (A: Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
 (hA: PlanarOuterFamilySeparated A),
 (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support: Set Square)) ⊆ P.faces) →
 let H
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/

/-!
Source statement, `lem:sos-small-locality` (Lemma 4.13 [`lem:sos-small-locality`]), :
* The first conjunct quantifies every planar `P,A,hA` and the source
 footprint containment premise; the `let H` is the actual intermediate.
* Its conclusions are changed cubes in the box enlarged by 2, new faces
 in the box enlarged by 3, and the source diameter bound.
* The second conjunct is precisely the periodic comparison statement
 in `PlanarHistoryCompactComparison`, with the same scopes.
* Exhaustive inner-stage confinement and literal test agreement are proved
 dependencies, not additional assumptions in this source node.
-/
