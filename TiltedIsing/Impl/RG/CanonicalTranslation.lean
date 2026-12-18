-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalLiftChoice

/-! # Translating canonical partial matchings

§4.1.1 [`sec:canonical-extension`]. The translation acts on the existing torus tile codes;
in sorting coordinates its physical displacement is the cyclic rotation
of the integral translation vector.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalTranslationTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Translation of the existing torus tile codes in sorting coordinates,
§4.1.1 [`sec:canonical-extension`]. Orientations and triangle colors are preserved. -/
def canonicalTileTranslation (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) :
    PeriodicTile n Θ₁ Θ₂ ≃ PeriodicTile n Θ₁ Θ₂ where
  toFun e := ((e.1.1 + QuotientAddGroup.mk (sortingTranslation t),e.1.2),e.2)
  invFun e := ((e.1.1 - QuotientAddGroup.mk (sortingTranslation t),e.1.2),e.2)
  left_inv e := by simp
  right_inv e := by simp

/-- Finite pattern translation; no reference tiling is selected. -/
def canonicalPatternTranslation {n Θ₁ Θ₂ : ℕ+} (t : HexCoord)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  (canonicalTileTranslation n Θ₁ Θ₂ t).finsetCongr P

theorem sortedProjection_translate {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (e : HexVertex × HexVertex) :
    projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge (translatedEdge t e)) =
      canonicalTileTranslation n Θ₁ Θ₂ t
        (projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  have hrot : sortingRotateEdge (translatedEdge t e) =
      translatedEdge (sortingTranslation t) (sortingRotateEdge e) :=
    Prod.ext (sortingRotateHex_translate t e.1) (sortingRotateHex_translate t e.2)
  rw [hrot]
  apply Prod.ext
  · by_cases hb : (sortingRotateHex e.1).2 = true <;>
      simp [projectPeriodicTile,translatedEdge,sortingRotateEdge,translateHex,hb,
        canonicalTileTranslation,quotientHex,QuotientAddGroup.mk_add]
  · exact edgeOrientation_translateSurfaceEdge _ _ _

/-- Every translated planar extension extends in the translated planar
reference, and projects injectively onto the translated torus pattern. -/
def CanonicalPlanarExtension.translate {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (t : HexCoord) : CanonicalPlanarExtension (canonicalPatternTranslation t P) := by
  let v : Cube := (-t.1,-t.2,0)
  have hv : -diagProj v = t := by ext <;> simp [diagProj,v]
  refine ⟨translatedPattern t E.pattern,latticeShiftReference v E.reference,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    change translatedEdge t f ∈ _
    rw [← hv]
    exact (latticeShiftReference_tiling v E.reference f).mpr (E.in_reference hf)
  · have heq : translatedPattern t E.pattern =
        E.pattern.image (fun e => (translateHex t e.1,translateHex t e.2)) := by
      simp only [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image]
      rfl
    rw [heq,triangleSupport_image_endpoints]
    exact connected_support_image _ E.connected _ (fun _ _ h => honeycomb_translate_adj t h)
  · simp only [translatedPattern,canonicalPatternTranslation,Equiv.finsetCongr_apply,
      Finset.map_eq_image,Finset.image_image]
    calc
      _ = E.pattern.image (fun e => canonicalTileTranslation n Θ₁ Θ₂ t
        (projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e))) := by
          apply Finset.image_congr
          intro e _
          exact sortedProjection_translate t e
      _ = _ := by
        have hh := congrArg (fun S : Finset (PeriodicTile n Θ₁ Θ₂) =>
          S.image (canonicalTileTranslation n Θ₁ Θ₂ t)) E.projects
        simpa only [Finset.image_image,Equiv.coe_toEmbedding,Function.comp_def] using hh
  · intro e he f hf h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    have heq : a = b := by
      apply E.injective ha hb
      apply (canonicalTileTranslation n Θ₁ Θ₂ t).injective
      change projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge (translatedEdge t a)) =
        projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge (translatedEdge t b)) at h
      simpa only [sortedProjection_translate] using h
    exact congrArg (translatedEdge t) heq

/-- Translation preserves the entire planar coefficient triple,
including the cutoff between thin and fat families. -/
theorem CanonicalPlanarExtension.translate_coefficients {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (t : HexCoord) (β : ℝ) (hR : 2 ≤ historyRadius β) :
    (E.translate t).coefficients β hR = E.coefficients β hR := by
  have h := planarCoefficientParts_translation (-t.1,-t.2,0) E.reference β hR E.pattern
  have ht : -diagProj (-t.1,-t.2,0) = t := by ext <;> simp [diagProj]
  rw [ht] at h
  exact h

/-- Canonical coefficients of small extendable patterns commute with
translations. Smallness of the translate is isolated here from the
coefficient argument. -/
theorem canonicalCoefficients_small_translation_of_small
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (t : HexCoord)
    (hs : IsSmallCanonicalPattern K hK P)
    (hst : IsSmallCanonicalPattern K hK (canonicalPatternTranslation t P))
    (E : CanonicalPlanarExtension P) :
    canonicalCoefficients K hK β hR (canonicalPatternTranslation t P) =
      canonicalCoefficients K hK β hR P := by
  rw [canonicalCoefficients_small_eq K hK hn β hR _ hst (E.translate t),
    E.translate_coefficients,canonicalCoefficients_small_eq K hK hn β hR P hs E]

end
end TiltedIsing.Impl.RG
