-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistorySectorAdmissible
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSectorChart

/-! # Deriving sector extendability from narrow actual local face data

§4.2 [`sec:sos-canonical`]. This is a proved gluing
ingredient for the marked transfer, never a restriction in the canonical
definition. The complete local occupied/vacant constraints are realized
by the prescribed-period down-set and its constructed admissibility slab.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistorySectorPatternTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A complete finite physical reference mask in a narrow coordinate box
has an actual compatible reference in the prescribed physical sector.
The sector extension is a conclusion, rather than a canonical premise. -/
theorem SosCanonicalPlanarExtension.torusExtension_of_faceWidth {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : SosCanonicalPlanarExtension P)
    (w : ℝ) (hw : 0 ≤ w)
    (hwidth : ∀ q ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
      ∀ r ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
      ∀ j : Fin 3, |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤ w)
    (hn : 2*(w+2) < (n : ℝ)) (hθ₁ : 2*(w+2) < (Θ₁ : ℝ))
    (hθ₂ : 2*(w+2) < (Θ₂ : ℝ)) : Nonempty (SosCanonicalTorusExtension P) := by
  let A := (planarHistory_patternFaces_finite E.reference E.pattern.tiles).toFinset
  let W := A.biUnion (fun q => {q.1.1, q.1.1 + TiltedIsing.unitVec q.1.2})
  obtain ⟨root⟩ := E.pattern.connected.nonempty
  obtain ⟨a, ha, _⟩ := (mem_triangleSupport_iff _ _).mp root.property
  let f : E.reference.tiling := ⟨a, E.in_reference ha⟩
  let q₀ : OrientedReferenceFace := ((E.reference.face f).1, true)
  have htile : SosFinitePlanarHistory.faceTile q₀ = a := E.reference.face_edge f
  have hq₀ : q₀ ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles} :=
    ⟨planarHistory_canonicalFace_mem E.reference f, htile.symm ▸ ha⟩
  let b : ℕ := ⌈w+1⌉₊
  have hble : w+1 ≤ (b : ℝ) := Nat.le_ceil _
  have hblt : (b : ℝ) < w+2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ w+1 by linarith)
    dsimp [b]
    linarith
  have hbn : 2*(b : ℤ) < (n : ℕ) := by
    have hh : 2*(b : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hh
  have hb₁ : 2*(b : ℤ) < (Θ₁ : ℕ) := by
    have hh : 2*(b : ℝ) < (Θ₁ : ℝ) := by linarith
    exact_mod_cast hh
  have hb₂ : 2*(b : ℤ) < (Θ₂ : ℕ) := by
    have hh : 2*(b : ℝ) < (Θ₂ : ℝ) := by linarith
    exact_mod_cast hh
  have hlocal : ∀ c ∈ W, ∀ j : Fin 3,
      cubeCoord q₀.1.1 j - b ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord q₀.1.1 j + b := by
    intro c hc j
    obtain ⟨q, hq, hc⟩ := Finset.mem_biUnion.mp hc
    have hq' := (planarHistory_patternFaces_finite E.reference E.pattern.tiles).mem_toFinset.mp hq
    have hh := hwidth q hq' q₀ hq₀ j
    have hr : |(cubeCoord c j : ℝ) - (cubeCoord q₀.1.1 j : ℝ)| ≤ w+1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · linarith
      · rw [planarHistory_cubeCoord_add_unit]
        push_cast
        rw [abs_le] at hh ⊢
        split_ifs <;> constructor <;> linarith
    have hz : |cubeCoord c j - cubeCoord q₀.1.1 j| ≤ (b : ℤ) := by
      exact_mod_cast hr.trans hble
    have hz' := abs_le.mp hz
    omega
  obtain ⟨ψ, hψ, he⟩ := planarHistory_prescribedSector_realization n Θ₁ Θ₂ b q₀.1.1 E.reference W hbn hb₁ hb₂ hlocal
  have hends : ∀ q ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
      ψ.1 q.1.1 = E.reference.spin q.1.1 ∧
      ψ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) = E.reference.spin (q.1.1 + TiltedIsing.unitVec q.1.2) := by
    intro q hq
    have ha : q ∈ A := (planarHistory_patternFaces_finite E.reference E.pattern.tiles).mem_toFinset.mpr hq
    exact ⟨he _ (Finset.mem_biUnion.mpr ⟨q, ha, by simp⟩), he _ (Finset.mem_biUnion.mpr ⟨q, ha, by simp⟩)⟩
  have hfaces := planarHistory_face_containment_of_endpoints E.reference (planarHistory_reference ψ hψ) E.pattern.tiles hends
  have hT : (E.pattern.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 := by
    intro e he
    let a : E.reference.tiling := ⟨e, E.in_reference he⟩
    let q : OrientedReferenceFace := ((E.reference.face a).1, true)
    have hq : q ∈ orientedReferenceFaces E.reference.spin ∧ SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles :=
      ⟨planarHistory_canonicalFace_mem E.reference a, by rw [show SosFinitePlanarHistory.faceTile q = e from E.reference.face_edge a]; exact he⟩
    have ht := planarHistory_faceTile_mem_tiling ψ hψ q (hfaces hq)
    rwa [show SosLocalPlanarHistory.faceTile q = e from E.reference.face_edge a] at ht
  refine ⟨⟨ψ, hψ, ?_⟩⟩
  intro t ht
  rw [← E.projects] at ht
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨e, hT he, rfl⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySectorPattern

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `SosCanonicalPlanarExtension.torusExtension_of_faceWidth`

```lean
theorem SosCanonicalPlanarExtension.torusExtension_of_faceWidth {n Θ₁ Θ₂ : ℕ+}
 {P: Finset (PeriodicTile n Θ₁ Θ₂)} (E: SosCanonicalPlanarExtension P)
 (w: ℝ) (hw: 0 ≤ w)
 (hwidth: ∀ q ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
 ∀ r ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
 ∀ j: Fin 3, |(cubeCoord q.1.1 j: ℝ) - (cubeCoord r.1.1 j: ℝ)| ≤ w)
 (hn: 2*(w+2) < (n: ℝ)) (hθ₁ : 2*(w+2) < (Θ₁ : ℝ))
 (hθ₂ : 2*(w+2) < (Θ₂ : ℝ)): Nonempty (SosCanonicalTorusExtension P)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
