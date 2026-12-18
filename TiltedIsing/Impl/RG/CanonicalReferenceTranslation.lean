-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalTranslationGeometry

/-! # Sector extendability under spatial translation

§4.1.1 [`sec:canonical-extension`]. Physical period relations commute with
translation. A translated patch remains in a translated reference of the
same prescribed monodromy, with no sector-gluing assertion required.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalReferenceTranslationTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Forget periodicity while retaining the actual physical coordinate
reference, as needed to reuse planar spatial translation. -/
def periodicPhysicalPlanarReference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : PlanarFootprintReference :=
  ⟨φ.spin,φ.monotone,φ.ends⟩

/-- Pulling back a physical reference by an arbitrary lattice translation
retains exactly its original prescribed physical periods. -/
def periodicReferenceLatticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) :
    PeriodicFootprintReference n Θ₁ Θ₂ where
  spin := latticeShiftSpin v φ.spin
  monotone := (latticeShiftReference v (periodicPhysicalPlanarReference φ)).monotone
  ends := (latticeShiftReference v (periodicPhysicalPlanarReference φ)).ends
  periodic c γ hγ := by
    change φ.spin (c+γ+v) = φ.spin (c+v)
    rw [show c+γ+v = c+v+γ by abel]
    exact φ.periodic _ _ hγ

theorem physicalProjection_translate {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (e : HexVertex × HexVertex) :
    projectPeriodicTile n Θ₁ Θ₂ (translatedEdge (sortingTranslation t) e) =
      canonicalTileTranslation n Θ₁ Θ₂ t (projectPeriodicTile n Θ₁ Θ₂ e) := by
  apply Prod.ext
  · by_cases hb : e.1.2 = true <;>
      simp [projectPeriodicTile,translatedEdge,translateHex,hb,
        canonicalTileTranslation,quotientHex,QuotientAddGroup.mk_add]
  · exact edgeOrientation_translateSurfaceEdge _ _ _

/-- A compatible reference for P gives a compatible reference for its
translate in the same sector, §4.1.1 [`sec:canonical-extension`]. -/
theorem periodicPatternExtendable_translation_forward {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hP : PeriodicPatternExtendable P) :
    PeriodicPatternExtendable (canonicalPatternTranslation t P) := by
  obtain ⟨φ,hφ⟩ := hP
  let d := sortingTranslation t
  let v : Cube := (-d.1,-d.2,0)
  have hv : -diagProj v = d := by ext <;> simp [diagProj,v]
  refine ⟨periodicReferenceLatticeShift φ v,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨e,he,hep⟩ := hφ hp
  refine ⟨translatedEdge d e,?_,?_⟩
  · change translatedEdge d e ∈ (latticeShiftReference v (periodicPhysicalPlanarReference φ)).tiling
    rw [← hv]
    exact (latticeShiftReference_tiling v (periodicPhysicalPlanarReference φ) e).mpr he
  · change projectPeriodicTile n Θ₁ Θ₂ (translatedEdge (sortingTranslation t) e) = _
    rw [physicalProjection_translate,hep]
    rfl

/-- Compatible-sector extendability is preserved in both directions. -/
theorem periodicPatternExtendable_translation_iff {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord) :
    PeriodicPatternExtendable (canonicalPatternTranslation t P) ↔
      PeriodicPatternExtendable P := by
  constructor
  · intro h
    have ht := periodicPatternExtendable_translation_forward _ (-t) h
    simpa only [canonicalPatternTranslation_inverse] using ht
  · exact periodicPatternExtendable_translation_forward P t

/-- Every zero branch of the actual canonical definition is translation
covariant. This includes nonsmall patterns absent from the physical sector. -/
theorem canonicalCoefficients_unextendable_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hs : ¬ IsSmallCanonicalPattern K hK P)
    (he : ¬ PeriodicPatternExtendable P) :
    canonicalCoefficients K hK β hR (canonicalPatternTranslation t P) =
      canonicalCoefficients K hK β hR P := by
  have hst : ¬ IsSmallCanonicalPattern K hK (canonicalPatternTranslation t P) :=
    fun h => hs ((isSmallCanonicalPattern_translation K hK P t).mp h)
  have het : ¬ PeriodicPatternExtendable (canonicalPatternTranslation t P) :=
    fun h => he ((periodicPatternExtendable_translation_iff P t).mp h)
  rw [canonicalCoefficients_large_unextendable K hK β hR _ hst het,
    canonicalCoefficients_large_unextendable K hK β hR _ hs he]

end
end TiltedIsing.Impl.RG
