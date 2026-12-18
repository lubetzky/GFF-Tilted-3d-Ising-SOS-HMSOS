-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryNormalDotRecovery
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicTileInjection
public import TiltedIsing.Impl.Sos.MixedEnvelopesThinNode

/-! # Physical pattern-face representatives of actual periodic summands

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every assigned source
footprint projects into the exact prescribed union. A compatible planar
pattern lift then supplies its actual physical reference-face representative.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicPatternFacesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual source summand inclusion places every assigned physical
footprint lozenge in the prescribed periodic pattern. -/
theorem planarHistory_periodicFootprint_subset_of_summandIncluded
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded B h P) (d : HistoryDefect h)
    (q : OrientedReferenceFace) (hq : q ∈ historyAssignedFootprint h d) :
    sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ P := by
  let C := (historyOverlapGraph h).connectedComponentMk d
  have hqC : q ∈ Interface.historyFootprint h C := Set.mem_iUnion₂.mpr ⟨d, rfl, hq⟩
  have ht : sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ sosStackCoverComponentPeriodicTiles h C := by
    change sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ (sosStackCoverComponentPeriodicTiles h C : Set _)
    rw [sosSmallLocality_componentTiles_eq_faces]
    exact ⟨q, hqC, rfl⟩
  have hsel := sosEnlargedComponentPattern_contains B h C ht
  have hu : sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ sosEnlargedHistoryUnion B h :=
    Set.mem_iUnion.mpr ⟨C, hsel⟩
  rwa [hi.2] at hu

/-- A face of the actual original reference whose quotient tile is in the
projected planar lift has a complete physical oriented-face representative
in that lift's full reference-face mask. -/
theorem planarHistory_periodicPatternFace_representative {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1)
    (ht : sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ Q.image (projectPeriodicTile n Θ₁ Θ₂)) :
    ∃ r ∈ {r ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile r ∈ Q},
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp ht
  obtain ⟨p, hp⟩ := hQ he
  let r : OrientedReferenceFace := (p.1, true)
  have hr : r ∈ orientedReferenceFaces φ.1 := by
    refine ⟨?_, p.2.1⟩
    change φ.1 p.1.1 ≠ φ.1 (p.1.1 + TiltedIsing.unitVec p.1.2)
    rw [p.2.1, p.2.2]
    decide
  have hrQ : SosFinitePlanarHistory.faceTile r ∈ Q := by
    change surfacePlaquetteEdge φ.1 p ∈ Q
    rwa [hp]
  refine ⟨r, ⟨hr, hrQ⟩, planarHistory_faceOrbit_eq_of_periodicTile_eq φ hφ r q hr hq ?_⟩
  change projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 p) = _
  rwa [hp]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicPatternFaces

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicFootprint_subset_of_summandIncluded`

```lean
theorem planarHistory_periodicFootprint_subset_of_summandIncluded
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (hi: sosEnlargedSummandIncluded B h P) (d: HistoryDefect h)
 (q: OrientedReferenceFace) (hq: q ∈ historyAssignedFootprint h d):
 sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ P
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicPatternFace_representative`

```lean
theorem planarHistory_periodicPatternFace_representative {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (q: OrientedReferenceFace) (hq: q ∈ orientedReferenceFaces φ.1)
 (ht: sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ Q.image (projectPeriodicTile n Θ₁ Θ₂)):
 ∃ r ∈ {r ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile r ∈ Q},
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
