-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComparison
public import TiltedIsing.Impl.Sos.PlanarHistoryLiftLocalization
public import TiltedIsing.Impl.Sos.SmallLocalityFaceWindow

/-! # Actual periodic-to-planar comparison on the connected physical lift

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The prescribed flat
diameter gives the actual finite pattern lift and its coordinate box.
All source-history and selected-tube embeddings follow from quantitative
smallness, with the actual tilted periods retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryLiftComparisonTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual periodic source coefficients equal the literal finite planar
history sums of the physical output lift. The copying chart, exhaustive
confinement, source tests and Boltzmann reindexing are all derived. -/
theorem planarHistory_physicalLift_coefficientComparison {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hne : P.Nonempty)
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (center : DiagonalPoint) (D : ℝ)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (hsmall : 30 * D + 75 < c * (n : ℝ))
    (htube : 6 * (D + historyRadius β + 11) < (n : ℝ)) :
    let Q := physicalOutputLift (physicalFootprintReference φ hφ) P center (D+1)
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P =
      sosPlanarEnlargedCoefficientAt (planarHistory_reference φ hφ) β Q ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P =
      sosPlanarEnlargedThinCoefficientAt (planarHistory_reference φ hφ) β Q ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P =
      sosPlanarEnlargedFatCoefficientAt (planarHistory_reference φ hφ) β Q := by
  let Q := physicalOutputLift (physicalFootprintReference φ hφ) P center (D+1)
  have hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1 := fun e he =>
    ((mem_physicalOutputLift _ _ _ _ _).mp he).2.2.1
  have himage : Q.image (projectPeriodicTile n Θ₁ Θ₂) = P :=
    physicalOutputLift_image (physicalFootprintReference φ hφ) P hP center D hdiam hcenter
  obtain ⟨L, U, hbox, hw, _⟩ := planarHistory_physicalLift_localization B φ hφ P hne hP center D hdiam hcenter
    c hc hc1 hθ₁ hθ₂ (by linarith)
  let G := planarHistory_boxCopyGeometry n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U (30*D+61) hw (by linarith)
  have hbox' : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j := by
    intro q hq
    apply hbox q
    change q ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _)
    rwa [planarHistory_periodicPatternFaces_coe]
  have hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ D+1 ∧
      periodDistance true (triangleCenter a.2) center ≤ D+1 := by
    intro a ha
    have hh := (mem_physicalOutputLift _ _ _ _ _).mp ha
    exact ⟨hh.1, hh.2.1⟩
  have he := G.periodicParts_eq_literal φ hφ β B B.historyLength_gt_one B.radiusLower Q hQ hbox' center (D+1) hb (by linarith)
  rwa [himage] at he

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryLiftComparison

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_physicalLift_coefficientComparison`

```lean
theorem planarHistory_physicalLift_coefficientComparison {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (hne: P.Nonempty)
 (hP: (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
 (center: DiagonalPoint) (D: ℝ)
 (hdiam: HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) D)
 (hcenter: flatTorusProjection n Θ₁ Θ₂ center ∈
 torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _))
 (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n: ℝ) ≤ Θ₁)
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) (hsmall: 30 * D + 75 < c * (n: ℝ))
 (htube: 6 * (D + historyRadius β + 11) < (n: ℝ)):
 let Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
