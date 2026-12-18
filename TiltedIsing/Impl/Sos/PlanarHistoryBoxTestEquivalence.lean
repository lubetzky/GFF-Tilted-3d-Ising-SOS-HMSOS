-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryAssignedGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicRecoveredFootprints

/-! # Actual complete summand tests from confinement geometry

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Either contributing test
now derives all footprint, component and selected-union geometry needed
by the comparison. No agreement of tests is assumed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryBoxTestsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (W : Finset Cube) (T : Set Cube) (hST : (W : Set Cube) ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ W,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, (W : Set Cube) ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' (W : Set Cube),
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))
    (h : SosLocalPlanarHistory φ (W : Set Cube))

variable
    (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 (W : Set Cube) h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (G₁ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 (W : Set Cube) h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL : 1 < historyLength β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hAW : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q}, q.1.1 ∈ W)
    (hBW : planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) ⊆ W)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ))

include G₀ G₁ hL hQ hbox hAW hBW hb hn in
/-- Assigned containment derives the full exact summand test comparison
and the actual thin/fat split on the same carrier. -/
theorem planarHistory_copyHistory_tests_of_assigned (hR : 0 ≤ historyRadius β)
    (hP : ∀ d, h.assignedFootprint d ⊆
      {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q}) :
    (sosEnlargedSummandIncluded B
      (sosSmallLocality_copyHistory φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandIncluded β Q) ∧
    (sosEnlargedSummandIsThin β
      (sosSmallLocality_copyHistory φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandThin β Q) := by
  obtain ⟨hfaces, hinj⟩ := planarHistory_local_testGeometry_of_assigned φ hφ W T hST hnb h G₀ _ hP hAW L U hbox hBW
  have hsel := planarHistory_local_selectedUnion_projection_injective φ hφ W h β hR Q hQ hP center r hb hn
  constructor
  · exact (planarHistory_copyHistory_summandIncluded φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h
      G₀ G₁ hfaces hinj β B hL Q hsel).trans (planarHistory_forget_summandIncluded φ W hφ h β Q).symm
  · exact (planarHistory_copyHistory_summandThin φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h
      G₀ G₁ hfaces hinj β Q (hsel.mono Set.subset_union_right)).trans
        (planarHistory_forget_summandThin φ W hφ h β Q).symm

include G₀ G₁ hL hQ hbox hAW hBW hb hn in
/-- The actual periodic test and the literal intrinsic planar test are
equivalent. All per-history geometry is derived from whichever test holds. -/
theorem planarHistory_copyHistory_summandIncluded_on_box (hR : 2 ≤ historyRadius β) :
    sosEnlargedSummandIncluded B
      (sosSmallLocality_copyHistory φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandIncluded β Q := by
  have hR0 : 0 ≤ historyRadius β := by linarith
  constructor
  · intro hi
    have hP := planarHistory_copyHistory_recovered_assigned φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h
      G₀ G₁ β B Q hQ (fun q hq => G₀.copy_mem (hAW q hq)) (fun q hq => G₁.copy_mem (hAW q hq)) hi
    exact (planarHistory_copyHistory_tests_of_assigned φ hφ W T hST hT hnb V hSV hstar hV h G₀ G₁ β B hL Q hQ
      L U hbox hAW hBW center r hb hn hR0 hP).1.mp hi
  · intro hi
    have hPf := (planarHistory_forget φ W hφ h).assignedFootprint_subset_of_summandIncluded β hR Q hi
    have hP : ∀ d, h.assignedFootprint d ⊆
        {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q} := by
      intro d
      have hh := hPf (planarHistory_forgetDefectEquiv φ W hφ h d)
      rwa [planarHistory_forget_assignedFootprint] at hh
    exact (planarHistory_copyHistory_tests_of_assigned φ hφ W T hST hT hnb V hSV hstar hV h G₀ G₁ β B hL Q hQ
      L U hbox hAW hBW center r hb hn hR0 hP).1.mpr hi

include G₀ G₁ hL hQ hbox hAW hBW hb hn in
/-- On an actually contributing source history, thin and fat are the
literal intrinsic classifications on the same recovered planar history. -/
theorem planarHistory_copyHistory_summandThin_on_box (hR : 2 ≤ historyRadius β)
    (hi : sosEnlargedSummandIncluded B
      (sosSmallLocality_copyHistory φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂))) :
    sosEnlargedSummandIsThin β
      (sosSmallLocality_copyHistory φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandThin β Q := by
  have hP := planarHistory_copyHistory_recovered_assigned φ hφ (W : Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h
    G₀ G₁ β B Q hQ (fun q hq => G₀.copy_mem (hAW q hq)) (fun q hq => G₁.copy_mem (hAW q hq)) hi
  exact (planarHistory_copyHistory_tests_of_assigned φ hφ W T hST hT hnb V hSV hstar hV h G₀ G₁ β B hL Q hQ
    L U hbox hAW hBW center r hb hn (by linarith) hP).2

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryBoxTestEquivalence

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_copyHistory_tests_of_assigned`

```lean
theorem planarHistory_copyHistory_tests_of_assigned (hR: 0 ≤ historyRadius β)
 (hP: ∀ d, h.assignedFootprint d ⊆
 {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q}):
 (sosEnlargedSummandIncluded B
 (sosSmallLocality_copyHistory φ hφ (W: Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandIncluded β Q) ∧
 (sosEnlargedSummandIsThin β
 (sosSmallLocality_copyHistory φ hφ (W: Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandThin β Q)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_copyHistory_summandIncluded_on_box`

```lean
theorem planarHistory_copyHistory_summandIncluded_on_box (hR: 2 ≤ historyRadius β):
 sosEnlargedSummandIncluded B
 (sosSmallLocality_copyHistory φ hφ (W: Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandIncluded β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_copyHistory_summandThin_on_box`

```lean
theorem planarHistory_copyHistory_summandThin_on_box (hR: 2 ≤ historyRadius β)
 (hi: sosEnlargedSummandIncluded B
 (sosSmallLocality_copyHistory φ hφ (W: Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂))):
 sosEnlargedSummandIsThin β
 (sosSmallLocality_copyHistory φ hφ (W: Set Cube) T W.finite_toSet hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ (planarHistory_forget φ W hφ h).summandThin β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
