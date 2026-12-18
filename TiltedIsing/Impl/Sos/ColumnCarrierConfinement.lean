-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierPatternFaces
public import TiltedIsing.Impl.Sos.ColumnCarrierSmallness

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance columnCarrierNodeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Periodic column confinement in the exact lifted pattern box, enlarged by
one lattice unit, with the size quantifiers (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosColumnCarrier_periodicConfinement (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      n₀ ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        HasFlatDiameter n Θ₁ Θ₂
          (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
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
  obtain ⟨c, hc, hc1, hlow⟩ := planarHistory_compactSlopes_bothLower K hK
  obtain ⟨η, hη, hηn⟩ := planarHistory_smallness_scales c hc hc1
  refine ⟨η, hη, ?_⟩
  intro β
  obtain ⟨N, hN⟩ := hηn 75
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hslope B φ hφ P hP hconn hdiam
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hlow' := hlow _ hslope
  have hθ₁ := (le_div_iff₀ hnpos).mp hlow'.1
  have hθ₂ := (le_div_iff₀ hnpos).mp hlow'.2
  let D := min (η * (n : ℝ)) (6 * P.card)
  have hD : 0 ≤ D := le_min (by positivity) (by positivity)
  have hdiamD : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D := by
    by_cases hh : η * (n : ℝ) ≤ 6 * P.card
    · simpa only [D, min_eq_left hh] using hdiam
    · simpa only [D, min_eq_right (le_of_not_ge hh)] using canonicalPattern_diameter_le_six_card P hconn
  have hscale := hN n hn D (min_le_left _ _)
  have hne : P.Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨t, ht, _⟩ := Finset.mem_biUnion.mp v.property
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hne
  obtain ⟨e, he, heP⟩ := hP ht
  let center := triangleCenter e.1
  have heP' : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := heP.symm ▸ ht
  have hadj : honeycomb.Adj e.1 e.2 := (planarHistory_reference φ hφ).isPerfectMatching.1 e he
  have hcenter := selectedTile_centroid_mem_region P e hadj heP' e.1 (Or.inl rfl)
  exact sosColumnCarrier_periodic_of_smallness B φ hφ P ⟨t, ht⟩ hP center D hdiamD hcenter
    c hc hc1 hθ₁ hθ₂ hscale.1 (min_le_right _ _) hD hconn

/-- `lem:sos-column-component#confinement`, §6.4 [`sec:sos-physical-limit`]:
both stages are confined by the literal coordinate box enlarged by one,
and the sum of the two physical column displacements is linear in the
pattern size, on the plane and under the periodic size regime. -/
theorem sosColumnCarrier_confinement (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    (∀ (φ : PlanarFootprintReference) (P : SosPlanarHistoryPattern)
      (hP : (P.tiles : Set _) ⊆ φ.tiling) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (h : SosFinitePlanarHistory φ) (hi : h.summandIncluded β P.tiles),
    ∃ hA : (sosColumnPatternFaces φ P.tiles).Nonempty,
      let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hA
      let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hA
      (∀ c, (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
        ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
      (∀ z : Square,
        (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
        |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
          700 * P.tiles.card)) ∧
    (    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      n₀ ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        HasFlatDiameter n Θ₁ Θ₂
          (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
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
              500 * P.card)) :=
  ⟨sosColumnCarrier_planarConfinement, sosColumnCarrier_periodicConfinement K hK⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `sosColumnCarrier_periodicConfinement`

```lean
theorem sosColumnCarrier_periodicConfinement (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
 n₀ ≤ (n: ℕ) → ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) (η * (n: ℝ)) →
 ∃ Q: Finset (HexVertex × HexVertex),
 (Q: Set _) ⊆ surfacePlaquetteImage φ.1 ∧
 Q.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q: Set _) ∧
 (honeycomb.induce (triangleSupport Q: Set _)).Connected ∧
 ∃ hA: (planarHistory_periodicPatternFaces φ hφ Q).Nonempty,
 let L := planarHistory_faceBoxLower (planarHistory_periodicPatternFaces φ hφ Q) hA
 let U := planarHistory_faceBoxUpper (planarHistory_periodicPatternFaces φ hφ Q) hA
 ∀ h: twoStepHistory n Θ₁ Θ₂ φ hφ, sosEnlargedSummandIncluded B h P →
 (∀ x, (h.intermediate x ≠ φ.1 x ∨ h.finalSurface x ≠ h.intermediate x) →
 (QuotientAddGroup.mk x: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
 (planarHistory_boxWindow L U: Set Cube)) ∧
 (∀ z: Square,
 (|TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| : ℝ) +
 |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
 500 * P.card)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `lem:sos-column-component#confinement`

```lean
theorem sosColumnCarrier_confinement (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 (∀ (φ : PlanarFootprintReference) (P: SosPlanarHistoryPattern)
 (hP: (P.tiles: Set _) ⊆ φ.tiling) (β : ℝ) (hR: 2 ≤ historyRadius β)
 (h: SosFinitePlanarHistory φ) (hi: h.summandIncluded β P.tiles),
 ∃ hA: (sosColumnPatternFaces φ P.tiles).Nonempty,
 let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hA
 let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hA
 (∀ c, (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
 ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
 (∀ z: Square,
 (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
 |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
 700 * P.tiles.card)) ∧
 ( ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
 n₀ ≤ (n: ℕ) → ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) (η * (n: ℝ)) →
 ∃ Q: Finset (HexVertex × HexVertex),
 (Q: Set _) ⊆ surfacePlaquetteImage φ.1 ∧
 Q.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q: Set _) ∧
 (honeycomb.induce (triangleSupport Q: Set _)).Connected ∧
 ∃ hA: (planarHistory_periodicPatternFaces φ hφ Q).Nonempty,
 let L := planarHistory_faceBoxLower (planarHistory_periodicPatternFaces φ hφ Q) hA
 let U := planarHistory_faceBoxUpper (planarHistory_periodicPatternFaces φ hφ Q) hA
 ∀ h: twoStepHistory n Θ₁ Θ₂ φ hφ, sosEnlargedSummandIncluded B h P →
 (∀ x, (h.intermediate x ≠ φ.1 x ∨ h.finalSurface x ≠ h.intermediate x) →
 (QuotientAddGroup.mk x: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
 (planarHistory_boxWindow L U: Set Cube)) ∧
 (∀ z: Square,
 (|TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| : ℝ) +
 |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
 500 * P.card))
```

* Planar carrier: actual finite `SosFinitePlanarHistory`, containing reference and connected planar pattern P.
* Relevant enlarged history: `hi: h.summandIncluded β P.tiles`; hR is the fixed source witness-radius regime.
* The physical face mask has one face per source tile, proved by `sosColumnPatternFaces_image` and `..._card`.
* Exact coordinate box: L,U are the minima and maxima of that mask, with fixed enlargement one on every axis.
* Both stage changes: the explicit disjunction on intermediate/reference and final/intermediate.
* Physical column displacements: the two columnHeight differences; their absolute sum is at most 700|P| on the plane.
* Periodic constant scope: η depends only on K; n₀ follows β, as authorized. All references and relevant histories follow n₀.
* Small periodic patterns: the flat-diameter premise and connectedness of their triangle support.
* Periodic confinement: physical period orbits of all changes belong to the exact lifted face box enlarged by one.
* Periodic displacement bound: the actual periodic heights satisfy the stronger 500|P| bound; hence the common absolute constant 700 works in both clauses.
* No embedding, confinement, energy or transport proof ingredient is a hypothesis of this node.
-/
