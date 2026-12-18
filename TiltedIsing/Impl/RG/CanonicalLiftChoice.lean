-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalLiftGeometry

/-! # Independence of the planar extension chosen by canonical coefficients

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Rooting two connected lifts at the same
triangle makes them identical in the embedded chart. The planar locality
and translation theorems then identify every coefficient part.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalLiftChoiceTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Two connected planar extensions of a small pattern differ by one
integral translation. The period condition is discharged for the canonical
cutoff below, rather than imposed on a source result. -/
theorem CanonicalPlanarExtension.eq_translated_of_embedded
    {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E F : CanonicalPlanarExtension P) (D : ℝ) (hD : 0 ≤ D)
    (hperiod : 6*(D+2) < (n : ℕ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D) :
    ∃ t : HexCoord, E.pattern = translatedPattern t F.pattern := by
  classical
  obtain ⟨root⟩ := E.connected.nonempty
  obtain ⟨e,he,_⟩ := (mem_triangleSupport_iff _ _).mp root.property
  have hep : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈ P := by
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
  have ht : sortingTranslation t ∈ diagonalLattice n Θ₁ Θ₂ := by
    have hb := congrArg Prod.fst hfe.symm
    have hh : quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex e.1) =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex f.1) := by
      simpa only [projectPeriodicTile,sortingRotateEdge,sortingRotateHex,heb,hfb,ite_true] using hb
    have hp := ((quotientHex_eq_iff _ _ _).mp hh).1
    have ht' : (sortingRotateHex e.1).1-(sortingRotateHex f.1).1 = sortingTranslation t := by
      ext <;> simp [sortingRotateHex,sortingTranslation,t,Prod.sub_def,heb,hfb] <;> ring
    rwa [ht'] at hp
  have hv : ∀ g ∈ translatedPattern t F.pattern,
      honeycomb.Adj g.1 g.2 ∧ g.1.2 = true := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hg
    change honeycomb.Adj (translateHex t a.1) (translateHex t a.2) ∧ a.1.2 = true
    exact ⟨honeycomb_translate_adj t (F.reference.isPerfectMatching.1 _ (F.in_reference ha)),
      planarReference_edge_black F.reference (F.in_reference ha)⟩
  have hc : (honeycomb.induce
      (triangleSupport (translatedPattern t F.pattern) : Set HexVertex)).Connected := by
    have heq : translatedPattern t F.pattern =
        F.pattern.image (fun e => (translateHex t e.1,translateHex t e.2)) := by
      simp only [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image]
      rfl
    rw [heq,triangleSupport_image_endpoints]
    exact connected_support_image _ F.connected _ (fun _ _ h => honeycomb_translate_adj t h)
  have hp : (translatedPattern t F.pattern).image
      (fun g => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge g)) = P := by
    rw [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image,Finset.image_image]
    calc
      _ = F.pattern.image (fun g => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge g)) := by
        apply Finset.image_congr
        intro g _
        exact sortedProjection_translate_period t ht g
      _ = P := F.projects
  refine ⟨t,canonicalLift_eq_of_common_root P E.pattern (translatedPattern t F.pattern)
    (fun g hg => ⟨E.reference.isPerfectMatching.1 _ (E.in_reference hg),
      planarReference_edge_black E.reference (E.in_reference hg)⟩)
    hv E.connected hc E.projects hp D hD hperiod hd e.1
    ((mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩) ?_⟩
  exact (mem_triangleSupport_iff _ _).mpr ⟨translatedEdge t f,
    (mem_translatedPattern t F.pattern f).mpr hf,Or.inl hroot.symm⟩

/-- The full/thin/fat planar coefficient triple is independent of both
the planar reference and the connected lift, §4.1.1 [`sec:canonical-extension`]. -/
theorem CanonicalPlanarExtension.coefficients_eq_of_embedded
    {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E F : CanonicalPlanarExtension P) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : ℝ) (hD : 0 ≤ D) (hperiod : 6*(D+2) < (n : ℕ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D) :
    E.coefficients β hR = F.coefficients β hR := by
  obtain ⟨t,ht⟩ := E.eq_translated_of_embedded F D hD hperiod hd
  let v : Cube := (-t.1,-t.2,0)
  have hv : -diagProj v = t := by ext <;> simp [diagProj,v]
  have hsub : (E.pattern : Set _) ⊆ (latticeShiftReference v F.reference).tiling := by
    intro e he
    rw [ht] at he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    change translatedEdge t f ∈ _
    rw [← hv]
    exact (latticeShiftReference_tiling v F.reference f).mpr (F.in_reference hf)
  have hl := planarCoefficientParts_locality (latticeShiftReference v F.reference)
    E.reference β hR E.pattern hsub E.in_reference E.connected
  have htrans := planarCoefficientParts_translation v F.reference β hR F.pattern
  rw [hv,← ht] at htrans
  exact hl.trans htrans

/-- Choice independence for the actual canonical definition, including
all three parts, §4.1.1 [`sec:canonical-extension`]. The absolute volume threshold instantiates
the standing large-volume convention at §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCoefficients_small_eq
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hs : IsSmallCanonicalPattern K hK P) (E : CanonicalPlanarExtension P) :
    canonicalCoefficients K hK β hR P = E.coefficients β hR := by
  have he : Nonempty (CanonicalPlanarExtension P) := ⟨E⟩
  rw [canonicalCoefficients_small K hK β hR P hs he]
  apply CanonicalPlanarExtension.coefficients_eq_of_embedded _ E β hR
    (periodicLocalityCutoff K hK * (n : ℕ))
  · exact mul_nonneg (periodicLocalityCutoff_pos K hK).le (Nat.cast_nonneg _)
  · have hn' : (1000 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
    have hb := mul_le_mul_of_nonneg_right (periodicLocalityCutoff_le K hK)
      (Nat.cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℕ))
    linarith
  · exact hs

/-- Any two admissible choices in the small branch give the same
full/thin/fat value; neither reference has to be in the torus sector. -/
theorem canonicalPlanarExtension_choice_independent
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hs : IsSmallCanonicalPattern K hK P) (E F : CanonicalPlanarExtension P) :
    E.coefficients β hR = F.coefficients β hR :=
  (canonicalCoefficients_small_eq K hK hn β hR P hs E).symm.trans
    (canonicalCoefficients_small_eq K hK hn β hR P hs F)

end
end TiltedIsing.Impl.RG

/-!
## Canonical small-branch choice independence

```lean
theorem canonicalCoefficients_small_eq
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hs : IsSmallCanonicalPattern K hK P) (E : CanonicalPlanarExtension P) :
    canonicalCoefficients K hK β hR P = E.coefficients β hR
```

* Fixed compact slope set and locality cutoff: `K`, `hK` and `IsSmallCanonicalPattern`.
* Standing large-volume convention, §4.1.1 [`sec:canonical-extension`]: the explicit absolute
  bound `hn : 1000 ≤ (n : ℕ)`. It is independent of β and every reference.
* Fixed inverse temperature and witness-scale regime: `β` and `hR`.
* Every small torus pattern: `P` and `hs`.
* Any extendable connected planar lift: `E : CanonicalPlanarExtension P`;
  this includes a full planar reference, containment, induced-support
  connectedness, exact projection and projection injectivity.
* No physical-sector extendability requirement: no periodic reference
  occurs in the statement.
* Value independent of the lift and its containing planar reference:
  equality is to `E.coefficients` for arbitrary `E`, not just the choice
  used in the definition. The tuple includes full, thin and fat parts.
* Large-branch choice independence remains `canonicalCoefficients_large`.

The locality cutoff in `CanonicalCoefficients.lean` is capped at `1/1000`.
`periodicLocalityCutoff_le_locality` proves that this only shrinks the
previous valid cutoff; `periodicLocalityCutoff_pos` proves positivity.
No source statement or frozen declaration is changed.

-/
