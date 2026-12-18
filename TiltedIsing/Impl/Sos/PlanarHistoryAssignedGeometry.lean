-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLocalBoxGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryTwoStageBox
public import TiltedIsing.Impl.Sos.PlanarHistorySelectedEmbedding

/-! # Full test geometry derived from assigned-footprint containment

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Actual assigned containment supplies the
full physical footprint embedding, while two-stage confinement supplies
the complete intermediate-face endpoints needed for carried transport.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Forgetting the selected window preserves full assigned containment,
with no missing or duplicated actual family member. -/
theorem planarHistory_forget_assigned_subset {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) (W : Finset Cube)
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (A : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ A) :
    ∀ d, (planarHistory_forget φ W hφ h).assignedFootprint d ⊆ A := by
  intro d
  obtain ⟨a, rfl⟩ := (planarHistory_forgetDefectEquiv φ W hφ h).surjective d
  rw [planarHistory_forget_assignedFootprint]
  exact hP a

/-- The full geometry needed by the actual periodic summand tests follows
from assigned containment and the actual source coordinate confinement. -/
theorem planarHistory_local_testGeometry_of_assigned {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (W : Finset Cube) (T : Set Cube) (hWT : (W : Set Cube) ⊆ T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ W,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (h : SosLocalPlanarHistory φ (W : Set Cube))
    (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 (W : Set Cube) h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (A : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ A)
    (hAW : ∀ q ∈ A, q.1.1 ∈ W) (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hBW : planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) ⊆ W) :
    (∀ g, ∀ q ∈ h.innerFootprint g,
      q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T) ∧
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint := by
  have hPf := planarHistory_forget_assigned_subset φ hφ W h A hP
  constructor
  · intro g q hq
    let a := (planarHistory_forgetFamilyEquiv φ W 1 h.intermediate h.innerDefects) g
    have hqa : q ∈ (planarHistory_forget φ W hφ h).innerFootprint a := hq
    have hb := (planarHistory_forget φ W hφ h).innerFootprint_box A hPf L U hbox a q hqa
    have hw : q.1.1 ∈ W := hBW ((planarHistory_mem_cubeBox _ _ q.1.1).mpr hb)
    exact ⟨hWT hw, (hnb q.1.2 q.1.1 hw).1⟩
  · apply (planarHistory_faceOrbit_injOn_cylinder n Θ₁ Θ₂ 0 G₀.buffer G₀.injective).mono
    intro q hq
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hq
    exact G₀.copy_mem (hAW q (hP d hd))

/-- Complete assigned containment supplies the actual selected-union
embedding required by the source periodic test comparison. -/
theorem planarHistory_local_selectedUnion_projection_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) (W : Finset Cube)
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (β : ℝ) (hR : 0 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hP : ∀ d, h.assignedFootprint d ⊆
      {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q})
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ)) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
      ((⋃ C, h.selectedPattern W.finite_toSet β C) ∪ (Q : Set _)) := by
  have hPf := planarHistory_forget_assigned_subset φ hφ W h _ hP
  have hj := (planarHistory_forget φ W hφ h).selectedUnion_projection_injective (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hR Q hQ
    ((planarHistory_forget φ W hφ h).componentTiles_subset_of_assigned Q hPf) center r hb hn
  let e := (planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv
  have he : (⋃ C, (planarHistory_forget φ W hφ h).selectedPattern β C) =
      (⋃ C, h.selectedPattern W.finite_toSet β C) := by
    rw [← e.surjective.iUnion_comp]
    simp only [e, planarHistory_forget_selectedPattern]
  rwa [he] at hj

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryAssignedGeometry

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_forget_assigned_subset`

```lean
theorem planarHistory_forget_assigned_subset {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) (W: Finset Cube)
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (A: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ A):
 ∀ d, (planarHistory_forget φ W hφ h).assignedFootprint d ⊆ A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_local_testGeometry_of_assigned`

```lean
theorem planarHistory_local_testGeometry_of_assigned {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (W: Finset Cube) (T: Set Cube) (hWT: (W: Set Cube) ⊆ T)
 (hnb: ∀ j: Fin 3, ∀ c ∈ W,
 c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
 (h: SosLocalPlanarHistory φ (W: Set Cube))
 (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 (W: Set Cube) h.OuterDefect
 (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
 (A: Set OrientedReferenceFace) (hP: ∀ d, h.assignedFootprint d ⊆ A)
 (hAW: ∀ q ∈ A, q.1.1 ∈ W) (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ A, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (hBW: planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) ⊆ W):
 (∀ g, ∀ q ∈ h.innerFootprint g,
 q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T) ∧
 Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_local_selectedUnion_projection_injective`

```lean
theorem planarHistory_local_selectedUnion_projection_injective {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) (W: Finset Cube)
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (β : ℝ) (hR: 0 ≤ historyRadius β)
 (Q: Finset (HexVertex × HexVertex)) (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hP: ∀ d, h.assignedFootprint d ⊆
 {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q})
 (center: DiagonalPoint) (r: ℝ)
 (hb: ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (hn: 6 * (r + historyRadius β + 10) < (n: ℝ)):
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
 ((⋃ C, h.selectedPattern W.finite_toSet β C) ∪ (Q: Set _))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
