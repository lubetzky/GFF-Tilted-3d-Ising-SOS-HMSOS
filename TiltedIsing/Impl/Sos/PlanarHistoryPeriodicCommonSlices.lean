-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicSliceImage

/-! # Common-reference portions of actual periodic slices

See the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Intersecting an inner stack
with the periodic original reference commutes with the complete slice
orbit identification, including the occupied-side label.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Oriented-face membership of a physical periodic field is determined
by its full oriented face orbit, including the normal and side labels. -/
theorem planarHistory_periodicFace_orbit_iff (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ orientedReferenceFaces (fun c => f (QuotientAddGroup.mk c)) ↔
      r ∈ orientedReferenceFaces (fun c => f (QuotientAddGroup.mk c)) := by
  have hc := congrArg (fun x => x.1.1) he
  have hp : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hbase : (QuotientAddGroup.mk q.1.1 : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk r.1.1 := QuotientAddGroup.eq_iff_sub_mem.mpr hp
  have hnormal : q.1.2 = r.1.2 := congrArg (fun x => x.1.2) he
  have hside : q.2 = r.2 := congrArg (fun x => x.2) he
  change (_ ≠ _ ∧ _ = _) ↔ (_ ≠ _ ∧ _ = _)
  simp only [QuotientAddGroup.mk_add, hbase, hnormal, hside]

/-- An orbit-invariant face test commutes with an established full image
equality. This retains the actual representative test on both sides. -/
theorem planarHistory_image_inter_of_invariant {X Y : Type*} (π : X → Y)
    (A B K : Set X) (he : π '' A = π '' B)
    (hK : ∀ x y, π x = π y → (x ∈ K ↔ y ∈ K)) :
    π '' (A ∩ K) = π '' (B ∩ K) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hm : π x ∈ π '' B := by rw [← he]; exact ⟨x, hx.1, rfl⟩
    obtain ⟨y, hy, hey⟩ := hm
    exact ⟨y, ⟨hy, (hK y x hey).mpr hx.2⟩, hey⟩
  · rintro ⟨y, hy, rfl⟩
    have hm : π y ∈ π '' A := by rw [he]; exact ⟨y, hy.1, rfl⟩
    obtain ⟨x, hx, hex⟩ := hm
    exact ⟨x, ⟨hx, (hK x y hex).mpr hy.2⟩, hex⟩

/-- The full actual inner common-reference slice has exactly the planar
common-reference slice orbits, with complete interval rows retained. -/
theorem planarHistory_copiedCommonSlice_orbits (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f g : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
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
      ({q ∈ axisReferenceFootprint i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) |
        q.1.2 = j ∧ (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk v} ∩ orientedReferenceFaces (fun c => g (QuotientAddGroup.mk c))) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      ({q ∈ axisReferenceFootprint i σ.1 (nbhd2 D) | q.1.2 = j ∧ axisPlanePoint i q.1.1 = v} ∩
        orientedReferenceFaces (fun c => g (QuotientAddGroup.mk c))) := by
  apply planarHistory_image_inter_of_invariant
  · exact planarHistory_copiedSlice_orbits n Θ₁ Θ₂ i f S D U V hSV hDV hU hnear hball hV σ v hv j
  · exact planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂ g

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

### `planarHistory_periodicFace_orbit_iff`

```lean
theorem planarHistory_periodicFace_orbit_iff (n Θ₁ Θ₂ : ℕ+)
 (f: Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (q r: OrientedReferenceFace)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r):
 q ∈ orientedReferenceFaces (fun c => f (QuotientAddGroup.mk c)) ↔
 r ∈ orientedReferenceFaces (fun c => f (QuotientAddGroup.mk c))
```

### `planarHistory_image_inter_of_invariant`

```lean
theorem planarHistory_image_inter_of_invariant {X Y: Type*} (π : X → Y)
 (A B K: Set X) (he: π '' A = π '' B)
 (hK: ∀ x y, π x = π y → (x ∈ K ↔ y ∈ K)):
 π '' (A ∩ K) = π '' (B ∩ K)
```

### `planarHistory_copiedCommonSlice_orbits`

```lean
theorem planarHistory_copiedCommonSlice_orbits (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (f g: Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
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
 ({q ∈ axisReferenceFootprint i
 (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
 (nbhd2 (axisSupportLift i ((QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) |
 q.1.2 = j ∧ (QuotientAddGroup.mk (axisPlanePoint i q.1.1): AxisSquareTorus n Θ₁ Θ₂ i) =
 QuotientAddGroup.mk v} ∩ orientedReferenceFaces (fun c => g (QuotientAddGroup.mk c))) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 ({q ∈ axisReferenceFootprint i σ.1 (nbhd2 D) | q.1.2 = j ∧ axisPlanePoint i q.1.1 = v} ∩
 orientedReferenceFaces (fun c => g (QuotientAddGroup.mk c)))
```

-/
