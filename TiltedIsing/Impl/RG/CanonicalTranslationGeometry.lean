-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalTranslation

/-! # Translation preserves the canonical smallness test

§4.1.1 [`sec:canonical-extension`]. The whole closed rhombus region translates on the flat
torus, so the diameter criterion is invariant, including wrapping regions.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalTranslationGeometryTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalTranslationGeometryVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- The triangle action underlying the existing tile translation. -/
def canonicalVertexTranslation (n Θ₁ Θ₂ : ℕ+) (t : HexCoord)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  (v.1 + QuotientAddGroup.mk (sortingTranslation t),v.2)

theorem canonicalPatternTranslation_inverse {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    canonicalPatternTranslation (-t) (canonicalPatternTranslation t P) = P := by
  simp only [canonicalPatternTranslation,Equiv.finsetCongr_apply,Finset.map_eq_image,
    Finset.image_image,Equiv.coe_toEmbedding,Function.comp_def]
  have he : (fun e : PeriodicTile n Θ₁ Θ₂ =>
      canonicalTileTranslation n Θ₁ Θ₂ (-t) (canonicalTileTranslation n Θ₁ Θ₂ t e)) = id := by
    funext e
    have ht : sortingTranslation (-t) = -sortingTranslation t := by
      ext <;> simp [sortingTranslation] <;> omega
    simp [canonicalTileTranslation,ht,QuotientAddGroup.mk_neg]
  rw [he,Finset.image_id]

theorem canonicalVertexTranslation_mk {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (v : HexVertex) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) (translateHex (sortingTranslation t) v) =
      canonicalVertexTranslation n Θ₁ Θ₂ t (quotientHex (diagonalLattice n Θ₁ Θ₂) v) := by
  simp [canonicalVertexTranslation,quotientHex,translateHex,QuotientAddGroup.mk_add]

theorem canonicalTileTranslation_edge {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (e : PeriodicTile n Θ₁ Θ₂) :
    periodicTileEdge n Θ₁ Θ₂ (canonicalTileTranslation n Θ₁ Θ₂ t e) =
      Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t) (periodicTileEdge n Θ₁ Θ₂ e) := by
  change s((e.1.1 + QuotientAddGroup.mk (sortingTranslation t),e.1.2),
    quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
      (e.1.1 + QuotientAddGroup.mk (sortingTranslation t),e.1.2) e.2) =
    s(canonicalVertexTranslation n Θ₁ Θ₂ t e.1,
      canonicalVertexTranslation n Θ₁ Θ₂ t
        (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) e.1 e.2))
  congr 1
  simp [quotientNeighbor,canonicalVertexTranslation,add_assoc,add_comm,add_left_comm]

theorem canonicalPatternTranslation_decodes {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicTilePattern n Θ₁ Θ₂ (canonicalPatternTranslation t P) =
      (periodicTilePattern n Θ₁ Θ₂ P).image
        (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) := by
  simp only [periodicTilePattern,canonicalPatternTranslation,Equiv.finsetCongr_apply,
    Finset.map_eq_image,Finset.image_image]
  apply Finset.image_congr
  intro e _
  exact canonicalTileTranslation_edge t e

/-- Forward translation of every point of the covered region, including
its closed triangle boundaries. -/
theorem canonicalCoveredRegion_translate_mem {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    {x : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) :
    x + flatTorusProjection n Θ₁ Θ₂ (realHex (sortingTranslation t)) ∈
      torusCoveredRegion n Θ₁ Θ₂
        (periodicTilePattern n Θ₁ Θ₂ (canonicalPatternTranslation t P) : Set _) := by
  classical
  obtain ⟨v,w,hadj,he,y,hy,rfl⟩ := hx
  refine ⟨translateHex (sortingTranslation t) v,translateHex (sortingTranslation t) w,
    honeycomb_translate_adj _ hadj,?_,y+realHex (sortingTranslation t),?_,?_⟩
  · rw [canonicalPatternTranslation_decodes]
    apply Finset.mem_image.mpr
    exact ⟨_,he,by simp only [Sym2.map_mk,canonicalVertexTranslation_mk]⟩
  · exact (lozengeRegion_translate_mem (sortingTranslation t) (v,w) y).mpr hy
  · simp only [flatTorusProjection,QuotientAddGroup.mk_add]

/-- Whole-region translation is a bijection. -/
theorem canonicalCoveredRegion_translation {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    torusCoveredRegion n Θ₁ Θ₂
        (periodicTilePattern n Θ₁ Θ₂ (canonicalPatternTranslation t P) : Set _) =
      (fun x => x + flatTorusProjection n Θ₁ Θ₂ (realHex (sortingTranslation t))) ''
        torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) := by
  apply Set.Subset.antisymm
  · intro x hx
    have h := canonicalCoveredRegion_translate_mem (-t) (canonicalPatternTranslation t P) hx
    rw [canonicalPatternTranslation_inverse] at h
    have ht : sortingTranslation (-t) = -sortingTranslation t := by
      ext <;> simp [sortingTranslation] <;> omega
    have hn : flatTorusProjection n Θ₁ Θ₂ (realHex (sortingTranslation (-t))) =
        -flatTorusProjection n Θ₁ Θ₂ (realHex (sortingTranslation t)) := by
      rw [ht]
      have hr : realHex (-sortingTranslation t) = -realHex (sortingTranslation t) := by
        ext <;> simp [realHex]
      rw [hr]
      simp only [flatTorusProjection,QuotientAddGroup.mk_neg]
    rw [hn] at h
    exact ⟨_,h,by simp⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact canonicalCoveredRegion_translate_mem t P hy

/-- Translating both Euclidean representatives preserves flat diameter. -/
theorem hasFlatDiameter_translate {n Θ₁ Θ₂ : ℕ+}
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (D : ℝ) (u : DiagonalPoint)
    (hW : HasFlatDiameter n Θ₁ Θ₂ W D) :
    HasFlatDiameter n Θ₁ Θ₂
      ((fun x => x + flatTorusProjection n Θ₁ Θ₂ u) '' W) D := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨a,b,ha,hb,hd⟩ := hW x hx y hy
  refine ⟨a+u,b+u,?_,?_,?_⟩
  · change QuotientAddGroup.mk (a+u) = _
    rw [QuotientAddGroup.mk_add]
    exact congrArg (fun x => x + flatTorusProjection n Θ₁ Θ₂ u) ha
  · change QuotientAddGroup.mk (b+u) = _
    rw [QuotientAddGroup.mk_add]
    exact congrArg (fun x => x + flatTorusProjection n Θ₁ Θ₂ u) hb
  · simpa [periodDistance,triangularDistanceSq,Prod.add_def] using hd

/-- Smallness is preserved by every integral translation. -/
theorem isSmallCanonicalPattern_translation (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord) :
    IsSmallCanonicalPattern K hK (canonicalPatternTranslation t P) ↔
      IsSmallCanonicalPattern K hK P := by
  have hf (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂))
      (hs : IsSmallCanonicalPattern K hK P) :
      IsSmallCanonicalPattern K hK (canonicalPatternTranslation t P) := by
    unfold IsSmallCanonicalPattern
    rw [canonicalCoveredRegion_translation]
    exact hasFlatDiameter_translate _ _ _ hs
  constructor
  · intro h
    simpa only [canonicalPatternTranslation_inverse] using hf (-t) _ h
  · exact hf t P

/-- Planar extendability is invariant under every translation; the
reference is transported rather than required to belong to a torus sector. -/
theorem canonicalPlanarExtension_translation_iff {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord) :
    Nonempty (CanonicalPlanarExtension (canonicalPatternTranslation t P)) ↔
      Nonempty (CanonicalPlanarExtension P) := by
  constructor
  · rintro ⟨E⟩
    have h := E.translate (-t)
    rw [canonicalPatternTranslation_inverse] at h
    exact ⟨h⟩
  · rintro ⟨E⟩
    exact ⟨E.translate t⟩

/-- The actual canonical definition is translation covariant on every
small pattern, including small patterns without any planar extension,
§4.1.1 [`sec:canonical-extension`]. All three coefficient parts are included. -/
theorem canonicalCoefficients_small_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hs : IsSmallCanonicalPattern K hK P) :
    canonicalCoefficients K hK β hR (canonicalPatternTranslation t P) =
      canonicalCoefficients K hK β hR P := by
  have hst := (isSmallCanonicalPattern_translation K hK P t).mpr hs
  by_cases he : Nonempty (CanonicalPlanarExtension P)
  · exact canonicalCoefficients_small_translation_of_small K hK hn β hR P t hs hst
      (Classical.choice he)
  · have het : ¬ Nonempty (CanonicalPlanarExtension (canonicalPatternTranslation t P)) :=
      fun h => he ((canonicalPlanarExtension_translation_iff P t).mp h)
    rw [canonicalCoefficients_small_unextendable K hK β hR _ hst het,
      canonicalCoefficients_small_unextendable K hK β hR _ hs he]

end
end TiltedIsing.Impl.RG

/-!
## Canonical covariance, small-pattern clause

```lean
theorem canonicalCoefficients_small_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hs : IsSmallCanonicalPattern K hK P) :
    canonicalCoefficients K hK β hR (canonicalPatternTranslation t P) =
      canonicalCoefficients K hK β hR P
```

* Slope set, temperature and scales: `K`, `hK`, `β`, `hR`.
* Source standing large-volume convention at §4.1.1 [`sec:canonical-extension`]: `hn : 1000 ≤ (n : ℕ)`.
* Every small pattern: `P` and `hs`. No reference, extension or nonzero
  coefficient premise is present.
* Every integral translation: `t : HexCoord`; its physical torus action
  is `canonicalPatternTranslation`, rotating displacement by the existing
  physical sorting coordinate change.
* Translation covariance, §4.1.1 [`sec:canonical-extension`]: the equality of full/thin/fat
  triples. Both extendable and nonextendable small patterns are included.
* This is the SMALL-pattern clause. Covariance on nonsmall patterns in
  the physical sector is not asserted by this theorem.

-/
