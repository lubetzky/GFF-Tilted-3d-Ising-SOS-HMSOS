-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicFootprintImage

/-! # Actual periodic normal-and-slot slices

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The complete periodic slice orbit image is the
image of the complete planar slice, rather than merely a restriction of
the periodic face set to the selected sheet.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Equality of physical oriented-face orbits preserves each sorting
plane's actual quotient slot as well as its normal and side labels. -/
theorem planarHistory_faceOrbit_labels (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q.1.2 = r.1.2 ∧
    (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i r.1.1) ∧ q.2 = r.2 := by
  have hc := congrArg (fun x => x.1.1) he
  have hp : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hphys : (QuotientAddGroup.mk q.1.1 : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk r.1.1 := QuotientAddGroup.eq_iff_sub_mem.mpr hp
  exact ⟨congrArg (fun x => x.1.2) he,
    physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ i q.1.1 r.1.1 hphys,
    congrArg (fun x => x.2) he⟩

/-- Full periodic and planar footprint slices have the same actual face
orbits, separately for every normal and embedded transverse slot. -/
theorem planarHistory_copiedSlice_orbits (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
    (S : Set Cube) (D U V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V) (hDV : D ⊆ V)
    (hU : nbhd2 D ⊆ U)
    (hnear : ∀ x ∈ nbhd2 D, ∀ y, x = y ∨ SqStarAdj x y → y ∈ U)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
    (v : Square) (hv : v ∈ U) (j : Fin 3) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      {q ∈ axisReferenceFootprint i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) |
        q.1.2 = j ∧ (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk v} =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      {q ∈ axisReferenceFootprint i σ.1 (nbhd2 D) | q.1.2 = j ∧ axisPlanePoint i q.1.1 = v} := by
  have he := planarHistory_copiedFootprint_orbits n Θ₁ Θ₂ i f S D U V hSV hDV hU hnear hball hV σ
  have hUV : U ⊆ V := fun x hx => hball x hx x (by simp [sqStarDist_eq_supDist])
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hmem : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          axisReferenceFootprint i σ.1 (nbhd2 D) := by
      rw [← he]
      exact ⟨q, hq.1, rfl⟩
    obtain ⟨r, hr, her⟩ := hmem
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ i r q her
    have hs : axisPlanePoint i r.1.1 = v :=
      hV (hUV (hU hr.2.1)) (hUV hv) (hl.2.1.trans hq.2.2)
    exact ⟨r, ⟨hr, hl.1.trans hq.2.1, hs⟩, her⟩
  · rintro ⟨r, hr, rfl⟩
    have hmem : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          axisReferenceFootprint i
            (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
            (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) := by
      rw [he]
      exact ⟨r, hr.1, rfl⟩
    obtain ⟨q, hq, heq⟩ := hmem
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ i q r heq
    refine ⟨q, ⟨hq, hl.1.trans hr.2.1, ?_⟩, heq⟩
    exact hl.2.1.trans (congrArg QuotientAddGroup.mk hr.2.2)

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

### `planarHistory_faceOrbit_labels`

```lean
theorem planarHistory_faceOrbit_labels (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (q r: OrientedReferenceFace)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r):
 q.1.2 = r.1.2 ∧
 (QuotientAddGroup.mk (axisPlanePoint i q.1.1): AxisSquareTorus n Θ₁ Θ₂ i) =
 QuotientAddGroup.mk (axisPlanePoint i r.1.1) ∧ q.2 = r.2
```

### `planarHistory_copiedSlice_orbits`

```lean
theorem planarHistory_copiedSlice_orbits (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (f: Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
 (S: Set Cube) (D U V: Set Square)
 (hSV: S ⊆ axisPlanePoint i ⁻¹' V) (hDV: D ⊆ V)
 (hU: nbhd2 D ⊆ U)
 (hnear: ∀ x ∈ nbhd2 D, ∀ y, x = y ∨ SqStarAdj x y → y ∈ U)
 (hball: ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (σ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
 (v: Square) (hv: v ∈ U) (j: Fin 3):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 {q ∈ axisReferenceFootprint i
 (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
 (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) |
 q.1.2 = j ∧ (QuotientAddGroup.mk (axisPlanePoint i q.1.1): AxisSquareTorus n Θ₁ Θ₂ i) =
 QuotientAddGroup.mk v} =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 {q ∈ axisReferenceFootprint i σ.1 (nbhd2 D) | q.1.2 = j ∧ axisPlanePoint i q.1.1 = v}
```

-/
