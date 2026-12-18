-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOrbits

/-! # Full periodic footprint images from an embedded planar sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every periodic footprint face can be translated
onto the selected transverse sheet, including its wall's second endpoint.
This upgrades the on-sheet mask identity to equality of full orbit images.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The full periodic footprint has exactly the physical face orbits of
its planar footprint when the support and a fixed neighborhood embed.
There is no additional height cutoff on the sorting fibers. -/
theorem planarHistory_copiedFootprint_orbits (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
    (S : Set Cube) (D U V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V) (hDV : D ⊆ V)
    (hU : nbhd2 D ⊆ U)
    (hnear : ∀ x ∈ nbhd2 D, ∀ y, x = y ∨ SqStarAdj x y → y ∈ U)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      axisReferenceFootprint i (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      axisReferenceFootprint i σ.1 (nbhd2 D) := by
  have hsheet := sosSmallLocality_copy_footprint_nbhd2_on_sheet n Θ₁ Θ₂ i f S D U V
    hSV hDV hball hV σ
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, ha, hdist⟩ := mem_nbhd2_exists hq.2.1
    obtain ⟨d, hd, hed⟩ := ha
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hed
    let δ := physicalPeriods n Θ₁ Θ₂ p
    let r := sosLocalityFaceShift δ q
    have hpa : a + axisPlanePoint i δ = d := by
      change a + axisPeriodMap n Θ₁ Θ₂ i p = d
      rw [hp]
      abel
    have hproj : axisPlanePoint i r.1.1 = axisPlanePoint i q.1.1 + axisPlanePoint i δ := by
      exact (axisProjection i).map_add q.1.1 δ
    have hrd : sqStarDist (axisPlanePoint i r.1.1) d ≤ 2 := by
      rw [hproj, ← hpa, planarHistory_sqStarDist_add]
      exact hdist
    have hrD := mem_nbhd2_of_sqStarDist_le hd hrd
    have hrU := hU hrD
    have hrU' := hnear _ hrD _ (axisBondColumns_related i r.1)
    have hr := (planarHistory_periodicFootprint_period n Θ₁ Θ₂ i
      (LocalCopy.copy _ f S σ).1
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D) p q).mpr hq
    have hrestricted : r ∈ axisReferenceFootprint i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (U ∩ nbhd2 (axisSupportLift i
          ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) :=
      ⟨hr.1, ⟨hrU, hr.2.1⟩, ⟨hrU', hr.2.2⟩⟩
    rw [hsheet] at hrestricted
    refine ⟨r, ⟨hrestricted.1, hrestricted.2.1.2, hrestricted.2.2.2⟩, ?_⟩
    exact planarHistory_orientedFace_period n Θ₁ Θ₂ p q
  · rintro ⟨q, hq, rfl⟩
    have hrestricted : q ∈ axisReferenceFootprint i σ.1 (U ∩ nbhd2 D) :=
      ⟨hq.1, ⟨hU hq.2.1, hq.2.1⟩, ⟨hU hq.2.2, hq.2.2⟩⟩
    rw [← hsheet] at hrestricted
    exact ⟨q, ⟨hrestricted.1, hrestricted.2.1.2, hrestricted.2.2.2⟩, rfl⟩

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

### `planarHistory_copiedFootprint_orbits`

```lean
theorem planarHistory_copiedFootprint_orbits (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (f: Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
 (S: Set Cube) (D U V: Set Square)
 (hSV: S ⊆ axisPlanePoint i ⁻¹' V) (hDV: D ⊆ V)
 (hU: nbhd2 D ⊆ U)
 (hnear: ∀ x ∈ nbhd2 D, ∀ y, x = y ∨ SqStarAdj x y → y ∈ U)
 (hball: ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (σ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 axisReferenceFootprint i (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
 (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 axisReferenceFootprint i σ.1 (nbhd2 D)
```

-/
