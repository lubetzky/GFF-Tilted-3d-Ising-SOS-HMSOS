-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryOrbitRecovery

/-! # Complete physical footprint recovery from source orbit containment

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The full original and intermediate footprints
are recovered from actual source representatives on an embedded sheet.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' S,
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))
    (h : SosLocalPlanarHistory φ S)

/-- Every complete planar outer footprint face is recovered literally
from its actual periodic representatives, without bounding sorting heights. -/
theorem planarHistory_copyHistory_outerFootprint_recovery
    (G : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (a : h.OuterDefect) (A : Set OrientedReferenceFace)
    (hA : ∀ q ∈ A, axisPlanePoint 0 q.1.1 ∈ G.buffer)
    (himages : ∀ q ∈ historyOuterFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a),
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q) :
    h.outerFootprint a ⊆ A := by
  refine planarHistory_face_subset_of_orbitImages n Θ₁ Θ₂ 0 G.buffer G.injective
    (h.outerFootprint a) A ?_ hA ?_
  · intro q hq
    exact G.buffer_mem _ (G.neighborhood_mem a hq.2.1) _ (by simp [sqStarDist_eq_supDist])
  · intro t ht
    rw [← planarHistory_copyHistory_outerFootprint_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h
      a G.testWindow G.buffer G.copy_mem (G.support_mem a) (G.neighborhood_mem a)
      (G.edge_mem a) G.buffer_mem G.injective] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    exact himages q hq

/-- Every complete planar inner footprint face is recovered literally
from its actual periodic representatives, without bounding sorting heights. -/
theorem planarHistory_copyHistory_innerFootprint_recovery
    (G : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (g : h.InnerDefect) (A : Set OrientedReferenceFace)
    (hA : ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ G.buffer)
    (himages : ∀ q ∈ historyInnerFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g),
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q) :
    h.innerFootprint g ⊆ A := by
  refine planarHistory_face_subset_of_orbitImages n Θ₁ Θ₂ 1 G.buffer G.injective
    (h.innerFootprint g) A ?_ hA ?_
  · intro q hq
    exact G.buffer_mem _ (G.neighborhood_mem g hq.2.1) _ (by simp [sqStarDist_eq_supDist])
  · intro t ht
    rw [← planarHistory_copyHistory_innerFootprint_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h
      g G.testWindow G.buffer G.copy_mem (G.support_mem g) (G.neighborhood_mem g)
      (G.edge_mem g) G.buffer_mem G.injective] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    exact himages q hq

/-- The full common inner footprint is recovered in the original reference
mask, retaining all actual inner owner incidences. -/
theorem planarHistory_copyHistory_innerCommonFootprint_recovery
    (G : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (g : h.InnerDefect) (A : Set OrientedReferenceFace)
    (hA : ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ G.buffer)
    (himages : ∀ q ∈ historyInnerFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g) ∩
        orientedReferenceFaces φ.1,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q) :
    h.innerFootprint g ∩ orientedReferenceFaces φ.1 ⊆ A := by
  refine planarHistory_face_subset_of_orbitImages n Θ₁ Θ₂ 1 G.buffer G.injective
    (h.innerFootprint g ∩ orientedReferenceFaces φ.1) A ?_ hA ?_
  · intro q hq
    exact G.buffer_mem _ (G.neighborhood_mem g hq.1.2.1) _ (by simp [sqStarDist_eq_supDist])
  · intro t ht
    rw [← planarHistory_copyHistory_innerCommonFootprint_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h
      g G.testWindow G.buffer G.copy_mem (G.support_mem g) (G.neighborhood_mem g)
      (G.edge_mem g) G.buffer_mem G.injective] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    exact himages q hq

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryFootprintRecovery

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_copyHistory_outerFootprint_recovery`

```lean
theorem planarHistory_copyHistory_outerFootprint_recovery
 (G: PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
 (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
 (a: h.OuterDefect) (A: Set OrientedReferenceFace)
 (hA: ∀ q ∈ A, axisPlanePoint 0 q.1.1 ∈ G.buffer)
 (himages: ∀ q ∈ historyOuterFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a),
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q):
 h.outerFootprint a ⊆ A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_copyHistory_innerFootprint_recovery`

```lean
theorem planarHistory_copyHistory_innerFootprint_recovery
 (G: PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
 (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
 (g: h.InnerDefect) (A: Set OrientedReferenceFace)
 (hA: ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ G.buffer)
 (himages: ∀ q ∈ historyInnerFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g),
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q):
 h.innerFootprint g ⊆ A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_copyHistory_innerCommonFootprint_recovery`

```lean
theorem planarHistory_copyHistory_innerCommonFootprint_recovery
 (G: PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
 (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
 (g: h.InnerDefect) (A: Set OrientedReferenceFace)
 (hA: ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ G.buffer)
 (himages: ∀ q ∈ historyInnerFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g) ∩
 orientedReferenceFaces φ.1,
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q):
 h.innerFootprint g ∩ orientedReferenceFaces φ.1 ⊆ A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
