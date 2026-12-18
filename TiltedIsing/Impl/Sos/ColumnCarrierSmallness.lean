-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierPeriodicBounds
public import TiltedIsing.Impl.Sos.PlanarHistoryCompactComparison
public import TiltedIsing.Impl.Sos.PlanarHistoryContributingPeriodic
public import TiltedIsing.Impl.RG.CanonicalCompletionExceptions

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance columnCarrierTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual fixed-distance box and physical height bounds for a small periodic
component; quantitative embedding inputs are discharged by the source node. -/
theorem sosColumnCarrier_periodic_of_smallness {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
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
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (hn : 30 * D + 75 < c * (n : ℝ))
    (hD : D ≤ 6 * P.card) (hD0 : 0 ≤ D)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ Q : Finset (HexVertex × HexVertex),
      (Q : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Q.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q : Set _) ∧
      (honeycomb.induce (triangleSupport Q : Set _)).Connected ∧
      ∃ hA : (planarHistory_periodicPatternFaces φ hφ Q).Nonempty,
        let L := planarHistory_faceBoxLower (planarHistory_periodicPatternFaces φ hφ Q) hA
        let U := planarHistory_faceBoxUpper (planarHistory_periodicPatternFaces φ hφ Q) hA
        ∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosEnlargedSummandIncluded B h P →
          (∀ x, (h.intermediate x ≠ φ.1 x ∨ h.finalSurface x ≠ h.intermediate x) →
            (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
              (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
                (planarHistory_boxWindow L U : Set Cube)) ∧
          (∀ z : Square,
            (|TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| : ℝ) +
            |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
              500 * P.card) := by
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
  have hloc (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (hi : sosEnlargedSummandIncluded B h P) :=
    planarHistory_periodicHistory_localization B φ hφ Q hQ L U hb
      (planarHistory_cubeBox_confinementEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U
        (30*D+61) hw (by linarith)) h (by rwa [himage])
  have hLU : L 2 ≤ U 2 := by
    obtain ⟨q,hq⟩ := hA
    exact (hb q hq 2).1.trans (hb q hq 2).2
  have hinj := planarHistory_cubeBox_axisEmbedding n Θ₁ Θ₂ 2 c hc hc1 hθ₁ hθ₂
    (fun j => L j - 1) (fun j => U j + 1) (30*D+63)
    (fun j => by have hh := hw j; push_cast at hh ⊢; linarith) (by linarith)
  have hcn : c * (n : ℝ) ≤ (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hemb : 6 * (D + 2) < (n : ℝ) := by linarith
  have hQconn := physicalOutputLift_connected (physicalFootprintReference φ hφ) P hP
    center D hemb hdiam hcenter hconn
  have hQinj := physicalOutputLift_projection_injective (physicalFootprintReference φ hφ)
    P center (D+1) (by linarith : 6 * (D+1) < (n : ℝ))
  refine ⟨Q, hQ, himage, hQinj, hQconn, hA, ?_⟩
  dsimp only
  intro h hi
  refine ⟨?_, ?_⟩
  · intro x hx
    by_contra hn
    obtain ⟨hH,hS⟩ := hloc h hi x hn
    rcases hx with hx | hx
    · exact hx hH
    · exact hx (hS.trans hH.symm)
  · intro z
    have hh := sosColumnCarrier_periodic_of_localization h L U hLU hinj (hloc h hi) z
    have hh' :
        (|TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| : ℝ) +
        |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
          2 * ((U 2 : ℝ) - L 2 + 3) := by exact_mod_cast hh
    have hw' := hw 2
    have hs : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.mpr hne
    push_cast at hw' hh' ⊢
    linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `sosColumnCarrier_periodic_of_smallness`

```lean
theorem sosColumnCarrier_periodic_of_smallness {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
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
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (hn : 30 * D + 75 < c * (n : ℝ))
    (hD : D ≤ 6 * P.card) (hD0 : 0 ≤ D)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ Q : Finset (HexVertex × HexVertex),
      (Q : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Q.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q : Set _) ∧
      (honeycomb.induce (triangleSupport Q : Set _)).Connected ∧
      ∃ hA : (planarHistory_periodicPatternFaces φ hφ Q).Nonempty,
        let L := planarHistory_faceBoxLower (planarHistory_periodicPatternFaces φ hφ Q) hA
        let U := planarHistory_faceBoxUpper (planarHistory_periodicPatternFaces φ hφ Q) hA
        ∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosEnlargedSummandIncluded B h P →
          (∀ x, (h.intermediate x ≠ φ.1 x ∨ h.finalSurface x ≠ h.intermediate x) →
            (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
              (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
                (planarHistory_boxWindow L U : Set Cube)) ∧
          (∀ z : Square,
            (|TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| : ℝ) +
            |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
              500 * P.card)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.
-/
