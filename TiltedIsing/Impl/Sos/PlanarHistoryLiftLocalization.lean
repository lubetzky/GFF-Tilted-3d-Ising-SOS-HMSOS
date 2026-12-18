-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBoxEmbedding
public import TiltedIsing.Impl.Sos.PlanarHistoryLiftAlignment

/-! # Actual source histories confined around the physical pattern lift

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. This derives the uniform
coordinate window from the prescribed periodic pattern's diameter.
There is no history-dependent confinement or neighborhood premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryLiftLocalizationTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The full physical reference-face mask of any nonempty contained
pattern is nonempty, including the actual normal and occupied-side labels. -/
theorem planarHistory_periodicPatternFaces_nonempty {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hne : Q.Nonempty) : (planarHistory_periodicPatternFaces φ hφ Q).Nonempty := by
  obtain ⟨e, he⟩ := hne
  let ψ := planarHistory_reference φ hφ
  let a : ψ.tiling := ⟨e, hQ he⟩
  refine ⟨((ψ.face a).1, true), ?_⟩
  change ((ψ.face a).1, true) ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _)
  rw [planarHistory_periodicPatternFaces_coe]
  exact ⟨planarHistory_canonicalFace_mem ψ a, by simpa only [SosFinitePlanarHistory.faceTile, ψ.face_edge a] using he⟩

/-- A sufficiently small periodic pattern supplies a common physical box
for every actual source summand. All three coordinate widths are bounded
uniformly by its diagonal diameter, and both stages are exhaustively
confined to the fixed one-step enlargement of that box. -/
theorem planarHistory_physicalLift_localization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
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
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (hn : 30 * D + 67 < c * (n : ℝ)) :
    ∃ L U : Fin 3 → ℤ,
      (∀ q ∈ planarHistory_periodicPatternFaces φ hφ
        (physicalOutputLift (physicalFootprintReference φ hφ) P center (D+1)),
        ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
      (∀ j, ((U j - L j : ℤ) : ℝ) ≤ 30 * D + 61) ∧
      ∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        sosEnlargedSummandIncluded B h P →
        ∀ x : Cube, (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
          (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
            (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube) →
          h.intermediate x = φ.1 x ∧ h.finalSurface x = φ.1 x := by
  let Q := physicalOutputLift (physicalFootprintReference φ hφ) P center (D+1)
  have hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1 := fun e he =>
    ((mem_physicalOutputLift _ _ _ _ _).mp he).2.2.1
  have himage : Q.image (projectPeriodicTile n Θ₁ Θ₂) = P :=
    physicalOutputLift_image (physicalFootprintReference φ hφ) P hP center D hdiam hcenter
  have hQne : Q.Nonempty := by
    have hh : (Q.image (projectPeriodicTile n Θ₁ Θ₂)).Nonempty := himage.symm ▸ hne
    exact Finset.image_nonempty.mp hh
  let A := planarHistory_periodicPatternFaces φ hφ Q
  have hA : A.Nonempty := planarHistory_periodicPatternFaces_nonempty φ hφ Q hQ hQne
  let L := planarHistory_faceBoxLower A hA
  let U := planarHistory_faceBoxUpper A hA
  have hb : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j :=
    planarHistory_faceBox_bounds A hA
  have hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ 30 * D + 61 := by
    apply planarHistory_faceBox_width A hA
    intro q hq r hr j
    have hq' : q ∈ orientedReferenceFaces φ.1 ∧ SosFinitePlanarHistory.faceTile q ∈ Q := by
      change q ∈ (A : Set _) at hq
      rw [planarHistory_periodicPatternFaces_coe] at hq
      exact hq
    have hr' : r ∈ orientedReferenceFaces φ.1 ∧ SosFinitePlanarHistory.faceTile r ∈ Q := by
      change r ∈ (A : Set _) at hr
      rw [planarHistory_periodicPatternFaces_coe] at hr
      exact hr
    have hh := planarHistory_liftFace_coordinate_width φ hφ P center (D+1)
      q r hq'.1 hr'.1 hq'.2 hr'.2 j
    linarith
  refine ⟨L, U, hb, hw, ?_⟩
  intro h hi
  apply planarHistory_periodicHistory_localization B φ hφ Q hQ L U hb
    (planarHistory_cubeBox_confinementEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U
      (30*D+61) hw (by linarith)) h
  rwa [himage]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryLiftLocalization

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicPatternFaces_nonempty`

```lean
theorem planarHistory_periodicPatternFaces_nonempty {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Q: Finset (HexVertex × HexVertex)) (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hne: Q.Nonempty): (planarHistory_periodicPatternFaces φ hφ Q).Nonempty
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_physicalLift_localization`

```lean
theorem planarHistory_physicalLift_localization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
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
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) (hn: 30 * D + 67 < c * (n: ℝ)):
 ∃ L U: Fin 3 → ℤ,
 (∀ q ∈ planarHistory_periodicPatternFaces φ hφ
 (physicalOutputLift (physicalFootprintReference φ hφ) P center (D+1)),
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
 (∀ j, ((U j - L j: ℤ): ℝ) ≤ 30 * D + 61) ∧
 ∀ h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 sosEnlargedSummandIncluded B h P →
 ∀ x: Cube, (QuotientAddGroup.mk x: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
 (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1): Set Cube) →
 h.intermediate x = φ.1 x ∧ h.finalSurface x = φ.1 x
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
