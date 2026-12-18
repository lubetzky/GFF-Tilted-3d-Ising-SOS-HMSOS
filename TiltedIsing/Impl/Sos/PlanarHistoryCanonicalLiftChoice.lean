-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalCoefficients
public import TiltedIsing.Impl.Sos.PlanarHistoryRawLiftGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTests

/-! # Canonical SOS planar lift-choice independence

Lemma 4.13 [`lem:sos-small-locality`]. Connected physical
lifts differ by one actual period translation. Literal planar histories
transport through that translation and between containing references.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryCanonicalLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- An auxiliary containing reference of a genuinely planar-extendable lift. -/
def SosCanonicalPlanarExtension.reference {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E : SosCanonicalPlanarExtension P) : PlanarFootprintReference := Classical.choose E.pattern.extendable

/-- The extension's auxiliary reference contains the complete actual lift. -/
theorem SosCanonicalPlanarExtension.in_reference {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E : SosCanonicalPlanarExtension P) : (E.pattern.tiles : Set _) ⊆ E.reference.tiling :=
  Classical.choose_spec E.pattern.extendable

/-- Translating by an actual diagonal period preserves physical tile projection. -/
theorem planarHistory_projection_translate_period {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (ht : t ∈ diagonalLattice n Θ₁ Θ₂) (e : HexVertex × HexVertex) :
    projectPeriodicTile n Θ₁ Θ₂ (translatedEdge t e) = projectPeriodicTile n Θ₁ Θ₂ e := by
  apply Prod.ext
  · by_cases hb : e.1.2 = true
    · simpa only [projectPeriodicTile, translatedEdge, translateHex, hb, Bool.false_eq_true, ↓reduceIte] using
        quotientHex_translate_period ht e.1
    · simpa only [projectPeriodicTile, translatedEdge, translateHex, hb, Bool.false_eq_true, ↓reduceIte] using
        quotientHex_translate_period ht e.2
  · exact edgeOrientation_translateSurfaceEdge _ _ _

/-- Two actual connected planar extensions of the same small pattern
differ by one integral period translation. -/
theorem SosCanonicalPlanarExtension.eq_translated_of_embedded
    {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E F : SosCanonicalPlanarExtension P) (D : ℝ) (hD : 0 ≤ D)
    (hperiod : 6*(D+2) < (n : ℕ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D) :
    ∃ t : HexCoord, E.pattern.tiles = translatedPattern t F.pattern.tiles := by
  classical
  obtain ⟨root⟩ := E.pattern.connected.nonempty
  obtain ⟨e,he,_⟩ := (mem_triangleSupport_iff _ _).mp root.property
  have hep : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := by
    rw [← E.projects]
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩
  rw [← F.projects] at hep
  obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hep
  have heb := planarReference_edge_black E.reference (E.in_reference he)
  have hfb := planarReference_edge_black F.reference (F.in_reference hf)
  let t : HexCoord := e.1.1-f.1.1
  have hroot : translateHex t f.1 = e.1 := by
    apply Prod.ext
    · change f.1.1 + (e.1.1-f.1.1) = e.1.1
      abel
    · exact hfb.trans heb.symm
  have ht : t ∈ diagonalLattice n Θ₁ Θ₂ := by
    have hb := congrArg Prod.fst hfe.symm
    have hh : quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 =
        quotientHex (diagonalLattice n Θ₁ Θ₂) f.1 := by
      simpa only [projectPeriodicTile, heb, hfb, ite_true] using hb
    exact ((quotientHex_eq_iff _ _ _).mp hh).1
  have hv : ∀ g ∈ translatedPattern t F.pattern.tiles,
      honeycomb.Adj g.1 g.2 ∧ g.1.2 = true := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hg
    change honeycomb.Adj (translateHex t a.1) (translateHex t a.2) ∧ a.1.2 = true
    exact ⟨honeycomb_translate_adj t (F.reference.isPerfectMatching.1 _ (F.in_reference ha)),
      planarReference_edge_black F.reference (F.in_reference ha)⟩
  have hc : (honeycomb.induce
      (triangleSupport (translatedPattern t F.pattern.tiles) : Set HexVertex)).Connected := by
    have heq : translatedPattern t F.pattern.tiles =
        F.pattern.tiles.image (fun e => (translateHex t e.1,translateHex t e.2)) := by
      simp only [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image]
      rfl
    rw [heq,triangleSupport_image_endpoints]
    exact connected_support_image _ F.pattern.connected _ (fun _ _ h => honeycomb_translate_adj t h)
  have hp : (translatedPattern t F.pattern.tiles).image
      (fun g => projectPeriodicTile n Θ₁ Θ₂ g) = P := by
    rw [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image,Finset.image_image]
    calc
      _ = F.pattern.tiles.image (fun g => projectPeriodicTile n Θ₁ Θ₂ g) := by
        apply Finset.image_congr
        intro g _
        exact planarHistory_projection_translate_period t ht g
      _ = P := F.projects
  refine ⟨t,planarHistory_rawLift_eq_of_common_root P E.pattern.tiles (translatedPattern t F.pattern.tiles)
    (fun g hg => ⟨E.reference.isPerfectMatching.1 _ (E.in_reference hg),
      planarReference_edge_black E.reference (E.in_reference hg)⟩)
    hv E.pattern.connected hc E.projects hp D hD hperiod hd e.1
    ((mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩) ?_⟩
  exact (mem_triangleSupport_iff _ _).mpr ⟨translatedEdge t f,
    (mem_translatedPattern t F.pattern.tiles f).mpr hf,Or.inl hroot.symm⟩

/-- The literal full/thin/fat bulk history sums are independent of the
connected lift chosen by the canonical small-pattern branch. -/
theorem SosCanonicalPlanarExtension.coefficients_eq_of_embedded
    {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E F : SosCanonicalPlanarExtension P) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : ℝ) (hD : 0 ≤ D) (hperiod : 6*(D+2) < (n : ℝ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D) :
    sosPlanarEnlargedParts β E.pattern = sosPlanarEnlargedParts β F.pattern := by
  obtain ⟨t, ht⟩ := E.eq_translated_of_embedded F D hD hperiod hd
  let v : Cube := (-t.1, -t.2, 0)
  have hv : -diagProj v = t := by ext <;> simp [diagProj, v]
  have hsub : (E.pattern.tiles : Set _) ⊆ (planarHistory_referenceShift v F.reference).tiling := by
    intro e he
    rw [ht] at he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    change translatedEdge t f ∈ _
    rw [← hv]
    exact (latticeShiftReference_tiling v F.reference f).mpr (F.in_reference hf)
  have hl := sosPlanarEnlargedParts_reference_independent_of_radius
    (planarHistory_referenceShift v F.reference) E.reference β hR E.pattern.tiles hsub E.in_reference E.pattern.connected
  have htrans := sosPlanarEnlargedParts_translation v F.reference β F.pattern.tiles
  have hpat : F.pattern.tiles.image (planarHistory_tileShift v) = E.pattern.tiles := by
    rw [ht, translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image]
    congr 1
    change translatedEdge (-diagProj v) = translatedEdge t
    rw [hv]
  rw [hpat] at htrans
  change (sosPlanarEnlargedCoefficientAt E.reference β E.pattern.tiles,
    sosPlanarEnlargedThinCoefficientAt E.reference β E.pattern.tiles,
    sosPlanarEnlargedFatCoefficientAt E.reference β E.pattern.tiles) =
    (sosPlanarEnlargedCoefficientAt F.reference β F.pattern.tiles,
      sosPlanarEnlargedThinCoefficientAt F.reference β F.pattern.tiles,
      sosPlanarEnlargedFatCoefficientAt F.reference β F.pattern.tiles)
  exact Prod.ext (hl.1.symm.trans htrans.1)
    (Prod.ext (hl.2.1.symm.trans htrans.2.1) (hl.2.2.symm.trans htrans.2.2))

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalLiftChoice

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `SosCanonicalPlanarExtension.reference`

```lean
def SosCanonicalPlanarExtension.reference {n Θ₁ Θ₂ : ℕ+} {P: Finset (PeriodicTile n Θ₁ Θ₂)}
 (E: SosCanonicalPlanarExtension P): PlanarFootprintReference
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalPlanarExtension.in_reference`

```lean
theorem SosCanonicalPlanarExtension.in_reference {n Θ₁ Θ₂ : ℕ+} {P: Finset (PeriodicTile n Θ₁ Θ₂)}
 (E: SosCanonicalPlanarExtension P): (E.pattern.tiles: Set _) ⊆ E.reference.tiling
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_projection_translate_period`

```lean
theorem planarHistory_projection_translate_period {n Θ₁ Θ₂ : ℕ+}
 (t: HexCoord) (ht: t ∈ diagonalLattice n Θ₁ Θ₂) (e: HexVertex × HexVertex):
 projectPeriodicTile n Θ₁ Θ₂ (translatedEdge t e) = projectPeriodicTile n Θ₁ Θ₂ e
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalPlanarExtension.eq_translated_of_embedded`

```lean
theorem SosCanonicalPlanarExtension.eq_translated_of_embedded
 {n Θ₁ Θ₂ : ℕ+} {P: Finset (PeriodicTile n Θ₁ Θ₂)}
 (E F: SosCanonicalPlanarExtension P) (D: ℝ) (hD: 0 ≤ D)
 (hperiod: 6*(D+2) < (n: ℕ))
 (hd: HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) D):
 ∃ t: HexCoord, E.pattern.tiles = translatedPattern t F.pattern.tiles
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalPlanarExtension.coefficients_eq_of_embedded`

```lean
theorem SosCanonicalPlanarExtension.coefficients_eq_of_embedded
 {n Θ₁ Θ₂ : ℕ+} {P: Finset (PeriodicTile n Θ₁ Θ₂)}
 (E F: SosCanonicalPlanarExtension P) (β : ℝ) (hR: 2 ≤ historyRadius β)
 (D: ℝ) (hD: 0 ≤ D) (hperiod: 6*(D+2) < (n: ℝ))
 (hd: HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) D):
 sosPlanarEnlargedParts β E.pattern = sosPlanarEnlargedParts β F.pattern
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
