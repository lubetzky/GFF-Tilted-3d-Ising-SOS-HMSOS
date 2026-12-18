-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicCoefficients

/-! # Translation covariance of the actual canonical definition

§4.1.1 [`sec:canonical-extension`]. Small patterns use planar covariance;
large patterns use actual quotient-fiber covariance and reference
independence. Both zero branches are transported as well.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalCovarianceTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- Neighbors translate with the triangle carrying their orientation. -/
theorem canonicalVertexTranslation_neighbor {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (q : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (canonicalVertexTranslation n Θ₁ Θ₂ t q) i =
      canonicalVertexTranslation n Θ₁ Θ₂ t (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q i) := by
  cases hb : q.2 <;> simp [quotientNeighbor,canonicalVertexTranslation,hb,add_assoc,add_comm,add_left_comm]

/-- Actual triangle supports translate as finite sets of quotient triangles. -/
theorem canonicalPatternTranslation_support {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicPatternSupport n Θ₁ Θ₂ (canonicalPatternTranslation t P) =
      (periodicPatternSupport n Θ₁ Θ₂ P).image (canonicalVertexTranslation n Θ₁ Θ₂ t) := by
  unfold periodicPatternSupport canonicalPatternTranslation
  rw [Equiv.finsetCongr_apply,Finset.map_eq_image,Finset.biUnion_image,Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro q hq
  simp only [Finset.image_insert,Finset.image_singleton]
  change {canonicalVertexTranslation n Θ₁ Θ₂ t q.1,
    quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (canonicalVertexTranslation n Θ₁ Θ₂ t q.1) q.2} = _
  rw [canonicalVertexTranslation_neighbor]

/-- Connectedness is transported with paths inside the translated
pattern's own triangle support. -/
theorem canonicalPatternTranslation_connected {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (canonicalPatternTranslation t P) : Set _)).Connected := by
  rw [canonicalPatternTranslation_support]
  let f := canonicalVertexTranslation n Θ₁ Θ₂ t
  let g : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)) →g
      ((honeycombTorus n Θ₁ Θ₂).induce
        (((periodicPatternSupport n Θ₁ Θ₂ P).image f) : Set _)) :=
    { toFun := fun q => ⟨f q.val,Finset.mem_image.mpr ⟨q.val,q.property,rfl⟩⟩
      map_rel' := by
        intro q r hqr
        obtain ⟨i,hi⟩ := hqr
        refine ⟨i,?_⟩
        change f r.val = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (f q.val) i
        rw [canonicalVertexTranslation_neighbor]
        exact congrArg f hi }
  apply hc.map g
  intro q
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp q.property
  exact ⟨⟨r,hr⟩,Subtype.ext he⟩

/-- A specified reference containing a pattern translates to a specified
reference containing its translated pattern, with the same monodromy. -/
theorem periodicPattern_occurs_sortedShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) :
    (canonicalPatternTranslation (-diagProj v) P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (periodicReferenceSortedShift φ v).spin := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨e,he,hep⟩ := hP hp
  let w := footprintSortCube v
  have hd : -diagProj w = sortingTranslation (-diagProj v) := by
    ext <;> simp [w,diagProj,footprintSortCube,sortingTranslation] <;> ring
  refine ⟨translatedEdge (-diagProj w) e,?_,?_⟩
  · exact (latticeShiftReference_tiling w (periodicPhysicalPlanarReference φ) e).mpr he
  · change projectPeriodicTile n Θ₁ Θ₂ (translatedEdge (-diagProj w) e) = _
    rw [hd,physicalProjection_translate,hep]
    rfl

/-- All canonical branches are translation covariant for connected torus
patterns, including small patterns absent from the prescribed sector.
The large-volume threshold instantiates the convention of §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCoefficients_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    canonicalCoefficients K hK β hR (canonicalPatternTranslation t P) =
      canonicalCoefficients K hK β hR P := by
  by_cases hs : IsSmallCanonicalPattern K hK P
  · exact canonicalCoefficients_small_translation K hK hn β hR P t hs
  · by_cases he : PeriodicPatternExtendable P
    · obtain ⟨φ,hφ⟩ := he
      let v : Cube := (-t.1,-t.2,0)
      have hv : -diagProj v = t := by ext <;> simp [v,diagProj]
      have hst : ¬ IsSmallCanonicalPattern K hK (canonicalPatternTranslation t P) :=
        fun h => hs ((isSmallCanonicalPattern_translation K hK P t).mp h)
      have hφt := periodicPattern_occurs_sortedShift φ v P hφ
      rw [hv] at hφt
      rw [canonicalCoefficients_large K hK β hR _ hst (periodicReferenceSortedShift φ v) hφt
        (canonicalPatternTranslation_connected t P hc),
        canonicalCoefficients_large K hK β hR P hs φ hφ hc]
      have hz := periodicCoefficientParts_latticeShift φ v β (historyBudget β) (historyLength β)
        (historyRadius β) (historyThinThreshold β) hR P
      change canonicalPeriodicParts β hR (periodicReferenceSortedShift φ v)
        (canonicalPatternTranslation (-diagProj v) P) = canonicalPeriodicParts β hR φ P at hz
      rwa [hv] at hz
    · exact canonicalCoefficients_unextendable_translation K hK β hR P t hs he

end
end TiltedIsing.Impl.RG

/-!
## Canonical translation covariance

```lean
theorem canonicalCoefficients_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    canonicalCoefficients K hK β hR (canonicalPatternTranslation t P) =
      canonicalCoefficients K hK β hR P
```

* Compact slope set: `K`, `hK`, fixing the positive canonical cutoff.
* Standing large-volume convention at §4.1.1 [`sec:canonical-extension`]: `hn : 1000 ≤ (n : ℕ)`.
* Inverse temperature and history scales: `β`, `hR`.
* Every connected torus pattern: `P`, `hc`; paths remain inside its
  own triangle support. No containing reference is assumed.
* Every lattice translation: `t`; `canonicalPatternTranslation` is the
  existing torus-tile carrier translated in the sorting coordinates.
* Translation covariance at §4.1.1 [`sec:canonical-extension`]: the conclusion
  is equality of actual full/thin/fat triples, on every canonical branch.
* Small-branch choice independence is discharged by
  `canonicalCoefficients_small_eq`. For nonsmall extendable patterns,
  the actual constrained quotient fibers, physical excess weights,
  complete footprint, tube witness, compatibility, support paths,
  overlap graph and good mass are all transported before reindexing
  the three coefficient sums. No activity-covariance premise is added.

-/
