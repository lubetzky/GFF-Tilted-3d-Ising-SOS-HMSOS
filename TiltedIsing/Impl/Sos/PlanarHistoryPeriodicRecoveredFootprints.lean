-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFootprintRecovery
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPatternFaces
public import TiltedIsing.Impl.Sos.PlanarHistorySelectedBounds
public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierTests

/-! # Recovering actual contributing footprints in the prescribed planar mask

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The source exact-union test bounds the
outer and common-inner orbit carriers. Embedded complete sorting sheets
recover their literal faces, and the creating-owner component identity
then recovers every full assigned footprint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryRecoveredTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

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

/-- The actual source summand test forces every planar assigned footprint
into the prescribed physical pattern, without any supplied planar test. -/
theorem planarHistory_copyHistory_recovered_assigned
    (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (G₁ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hAV₀ : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      axisPlanePoint 0 q.1.1 ∈ G₀.buffer)
    (hAV₁ : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      axisPlanePoint 1 q.1.1 ∈ G₁.buffer)
    (hi : sosEnlargedSummandIncluded B
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂))) :
    ∀ d, h.assignedFootprint d ⊆
      {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q} := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let A := {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q}
  have hO (a : h.OuterDefect) : h.outerFootprint a ⊆ A := by
    apply planarHistory_copyHistory_outerFootprint_recovery φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ a A hAV₀
    intro q hq
    exact planarHistory_periodicPatternFace_representative φ hφ Q hQ q hq.1
      (planarHistory_periodicFootprint_subset_of_summandIncluded B k _ hi
        (Sum.inl (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a)) q hq)
  have hI (g : h.InnerDefect) : h.innerFootprint g ∩ orientedReferenceFaces φ.1 ⊆ A := by
    apply planarHistory_copyHistory_innerCommonFootprint_recovery φ hφ S T hS hST hT hnb V hSV hstar hV h G₁ g A hAV₁
    intro q hq
    have hc : q ∈ historyAssignedFootprint k
        (Sum.inr (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g)) :=
      Set.mem_iUnion₂.mpr ⟨q, hq.1, Or.inl ⟨rfl, hq.1.1, hq.2⟩⟩
    exact planarHistory_periodicPatternFace_representative φ hφ Q hQ q hq.2
      (planarHistory_periodicFootprint_subset_of_summandIncluded B k _ hi _ q hc)
  intro d q hq
  have hc : q ∈ h.componentFootprint (h.overlapGraph.connectedComponentMk d) :=
    Set.mem_iUnion₂.mpr ⟨d, by simp, hq⟩
  rw [h.componentFootprint_eq_outer_union_common] at hc
  rcases hc with hc | hc
  · obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hc
    exact hO a ha
  · obtain ⟨g, _, hg⟩ := Set.mem_iUnion₂.mp hc
    exact hI g hg

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicRecoveredFootprints

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_copyHistory_recovered_assigned`

```lean
theorem planarHistory_copyHistory_recovered_assigned
 (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
 (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
 (G₁ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
 (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
 (β : ℝ) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (Q: Finset (HexVertex × HexVertex)) (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hAV₀ : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
 axisPlanePoint 0 q.1.1 ∈ G₀.buffer)
 (hAV₁ : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
 axisPlanePoint 1 q.1.1 ∈ G₁.buffer)
 (hi: sosEnlargedSummandIncluded B
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂))):
 ∀ d, h.assignedFootprint d ⊆
 {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q}
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
