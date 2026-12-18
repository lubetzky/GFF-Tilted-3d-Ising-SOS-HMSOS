-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicHistoryGraph

/-! # Recovering complete physical faces from embedded orbit representatives

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Full sorting cylinders embed without a
height cutoff. Thus periodic face containment recovers literal physical
face containment on the chosen transverse sheet, even for tall walls.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Full physical face orbits are injective on every embedded transverse
cylinder; the sorting coordinate has no artificial truncation. -/
theorem planarHistory_faceOrbit_injOn_cylinder (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
      {q : OrientedReferenceFace | axisPlanePoint i q.1.1 ∈ V} := by
  intro q hq r hr he
  have hc := congrArg (fun x => x.1.1) he
  have hp : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hb : q.1.1 = r.1.1 := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV hq hr
    (QuotientAddGroup.eq_iff_sub_mem.mpr hp)
  exact Prod.ext (Prod.ext hb (congrArg (fun x => x.1.2) he))
    ((planarHistory_faceOrbit_labels n Θ₁ Θ₂ i q r he).2.2)

/-- Actual face-orbit containment recovers exact complete-face containment
when both carriers use one embedded transverse sheet. -/
theorem planarHistory_face_subset_of_orbitImages (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (A B : Set OrientedReferenceFace)
    (hAV : ∀ q ∈ A, axisPlanePoint i q.1.1 ∈ V)
    (hBV : ∀ q ∈ B, axisPlanePoint i q.1.1 ∈ V)
    (himage : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A ⊆
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B) : A ⊆ B := by
  intro q hq
  obtain ⟨r, hr, her⟩ := himage ⟨q, hq, rfl⟩
  have he := planarHistory_faceOrbit_injOn_cylinder n Θ₁ Θ₂ i V hV (hBV r hr) (hAV q hq) her
  exact he ▸ hr

/-- Orbit representatives in a fixed physical window bound every actual
face of a supported planar footprint, rather than just its sampled dots. -/
theorem planarHistory_face_bases_subset_of_orbitImages (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (A B : Set OrientedReferenceFace) (W : Set Cube)
    (hAV : ∀ q ∈ A, axisPlanePoint i q.1.1 ∈ V)
    (hBW : ∀ q ∈ B, q.1.1 ∈ W)
    (hWV : W ⊆ axisPlanePoint i ⁻¹' V)
    (himage : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A ⊆
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B) :
    ∀ q ∈ A, q.1.1 ∈ W := by
  intro q hq
  exact hBW q (planarHistory_face_subset_of_orbitImages n Θ₁ Θ₂ i V hV A B hAV
    (fun r hr => hWV (hBW r hr)) himage hq)

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryOrbitRecovery

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_faceOrbit_injOn_cylinder`

```lean
theorem planarHistory_faceOrbit_injOn_cylinder (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (V: Set Square)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V):
 Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
 {q: OrientedReferenceFace | axisPlanePoint i q.1.1 ∈ V}
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_face_subset_of_orbitImages`

```lean
theorem planarHistory_face_subset_of_orbitImages (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (V: Set Square)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (A B: Set OrientedReferenceFace)
 (hAV: ∀ q ∈ A, axisPlanePoint i q.1.1 ∈ V)
 (hBV: ∀ q ∈ B, axisPlanePoint i q.1.1 ∈ V)
 (himage: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A ⊆
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B): A ⊆ B
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_face_bases_subset_of_orbitImages`

```lean
theorem planarHistory_face_bases_subset_of_orbitImages (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (V: Set Square)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (A B: Set OrientedReferenceFace) (W: Set Cube)
 (hAV: ∀ q ∈ A, axisPlanePoint i q.1.1 ∈ V)
 (hBW: ∀ q ∈ B, q.1.1 ∈ W)
 (hWV: W ⊆ axisPlanePoint i ⁻¹' V)
 (himage: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A ⊆
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B):
 ∀ q ∈ A, q.1.1 ∈ W
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
