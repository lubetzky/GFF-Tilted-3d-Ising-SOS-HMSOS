-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationEquiv
public import TiltedIsing.Impl.Interface.IsolatedPatchPeriodic

/-! # Full physical period orbits of footprint faces

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The full periodic footprints are unions of
physical translates of their selected-sheet lifts. Sorting-plane period
maps retain the complete height offsets.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Physical translation by a period does not change the actual oriented
face orbit; normal direction and occupied-side labels are retained. -/
theorem planarHistory_orientedFace_period (n Θ₁ Θ₂ : ℕ+) (p : Square)
    (q : OrientedReferenceFace) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [interface_quotientPhysicalPeriods]
      exact ⟨p, by simp [sosLocalityFaceShift, Equiv.coe_fn_mk]⟩
    · rfl
  · rfl

/-- A lifted transverse support keeps its whole projected-period orbit. -/
theorem planarHistory_transverseSupport_period (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (p : Square) :
    (fun x : Square => x + axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p)) ⁻¹'
      axisSupportLift i D = axisSupportLift i D := by
  ext x
  have he : (QuotientAddGroup.mk (x + axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p)) :
      AxisSquareTorus n Θ₁ Θ₂ i) = QuotientAddGroup.mk x := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨p, by simp [axisPeriodMap, axisProjection]⟩
  change (QuotientAddGroup.mk _ : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D ↔
    (QuotientAddGroup.mk _ : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
  rw [he]

/-- The actual radius-two footprint mask is invariant under every physical
period, before taking any slice or restricting to a selected sheet. -/
theorem planarHistory_periodicFootprint_period (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (p : Square) (q : OrientedReferenceFace) :
    sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈
      axisReferenceFootprint i (fun c => f (QuotientAddGroup.mk c)) (nbhd2 (axisSupportLift i D)) ↔
    q ∈ axisReferenceFootprint i (fun c => f (QuotientAddGroup.mk c)) (nbhd2 (axisSupportLift i D)) := by
  let δ := physicalPeriods n Θ₁ Θ₂ p
  let σ : Cube → Bool := fun c => f (QuotientAddGroup.mk c)
  have hσ : sosLocalitySpinShift δ σ = σ := by
    funext c
    exact sosPhysicalPullback_periodic n Θ₁ Θ₂ f p c
  have hD := planarHistory_transverseSupport_period n Θ₁ Θ₂ i D p
  have he := sosLocality_axisReferenceFootprint_shift i δ σ (axisSupportLift i D)
  rw [hσ, hD] at he
  exact (Set.ext_iff.mp he q).symm

/-- Transverse square distance is unchanged by a common translation. -/
theorem planarHistory_sqStarDist_add (x y p : Square) :
    sqStarDist (x + p) (y + p) = sqStarDist x y := by
  simp [sqStarDist_eq_supDist, Prod.add_def]

end
end TiltedIsing.Impl.Sos
end

/-!
## Complete orbit and decoded-change transport

Statements are verbatim in the module's namespace and section variables.

* Period data: `n Θ₁ Θ₂` use the actual physical period lattice and each
 sorting direction's own projected period quotient, including offsets.
* Actual periodic states: `f` and `g` are fields on the physical quotient;
 `σ` is a full selected-sheet lifted state, unchanged off `S`.
* Embedded support data: `D`, `U`, `V` and `hSV`, `hDV`, `hU`, `hnear`,
 `hball`, `hV` explicitly require the supported sheet, both endpoints of
 every wall, and a fixed surrounding neighborhood to embed. These are
 construction-helper premises, not extra hypotheses of a source node.
* Slice labels: `i` is the actual sorting axis, `j` the face normal,
 `v`, `hv` the embedded slot. Both normal and occupied-side labels are
 retained in the physical face orbit and in the conclusion.
* Full image conclusions compare the complete periodic footprint/slice
 orbit images with the complete planar images. They do not restrict the
 periodic face set to a bounded height sample or only to the chosen sheet.
* Common-reference conclusions intersect with the actual original
 periodic reference. Its face test is proved orbit-invariant, preserving
 the complete common inner interval rather than a chosen representative.
* Planar reference hypotheses: `φ`, `ψ`, `P`, `hP`, `hψP` are actual
 references and the prescribed carried physical pattern. Local reference
 agreement is derived from that pattern by the preceding construction.
* Decoding conclusions preserve the exact changed cubes of each full
 configuration and each isolated stage candidate, and the canonical
 modification window itself, with the actual intermediate inner reference.
* The common-window existence quantifier precedes every compatible
 reference and every contributing history. Compatibility is an equal
 physical lift of the finite pattern, with `hR` in the source radius regime.
* These helpers do not assert the uniform coordinate-diameter estimate
 or identify complete actual component/enlargement tests with periodic
 coefficients. Those source obligations still require their instantiations.

### `planarHistory_orientedFace_period`

```lean
theorem planarHistory_orientedFace_period (n Θ₁ Θ₂ : ℕ+) (p: Square)
 (q: OrientedReferenceFace):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
 (sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q
```

### `planarHistory_transverseSupport_period`

```lean
theorem planarHistory_transverseSupport_period (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (D: Set (AxisSquareTorus n Θ₁ Θ₂ i)) (p: Square):
 (fun x: Square => x + axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p)) ⁻¹'
 axisSupportLift i D = axisSupportLift i D
```

### `planarHistory_periodicFootprint_period`

```lean
theorem planarHistory_periodicFootprint_period (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (f: Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
 (D: Set (AxisSquareTorus n Θ₁ Θ₂ i)) (p: Square) (q: OrientedReferenceFace):
 sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈
 axisReferenceFootprint i (fun c => f (QuotientAddGroup.mk c)) (nbhd2 (axisSupportLift i D)) ↔
 q ∈ axisReferenceFootprint i (fun c => f (QuotientAddGroup.mk c)) (nbhd2 (axisSupportLift i D))
```

### `planarHistory_sqStarDist_add`

```lean
theorem planarHistory_sqStarDist_add (x y p: Square):
 sqStarDist (x + p) (y + p) = sqStarDist x y
```

-/
