-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComponentSlices
public import TiltedIsing.Impl.Sos.SmallLocalityPlanarEnergy

/-! # Actual copied component excesses

§3.2.3 [`sec:sos-positive-expansion`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Copying preserves the isolated
energy of every actual member, with its actual stage reference, and hence
the allocation of excess to every matched source base component.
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
    (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (G₁ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (hfaces : ∀ g, ∀ q ∈ h.innerFootprint g,
      q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)

/-- Each actual copied history member retains its full isolated physical
bond energy, with the actual intermediate reference in the inner stage. -/
theorem planarHistory_copyHistory_defectExcess (d : h.Defect) :
    historyDefectExcess (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_defectEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h d) = h.defectExcess d := by
  cases d with
  | inl a =>
    change (TiltedIsing.isingEnergy n
      (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.configuration : ℝ) -
      TiltedIsing.isingEnergy n φ.1 = _
    rw [planarHistory_copyHistory_outer_configuration]
    have he := sosSmallLocality_planarPair_energy φ S T hS hST hT hnb
      a.1.1 (sosSmallLocality_baseState φ S)
    rw [sosSmallLocality_copy_baseState φ S] at he
    exact he.symm
  | inr a =>
    change (TiltedIsing.isingEnergy n
      (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.configuration : ℝ) -
      TiltedIsing.isingEnergy n
        (fun c => (LocalCopy.copy _ _ S h.intermediate).1 (QuotientAddGroup.mk c)) = _
    rw [planarHistory_copyHistory_inner_configuration]
    exact (sosSmallLocality_planarPair_energy φ S T hS hST hT hnb a.1.1 h.intermediate).symm

/-- The source's total component excess equals the intrinsic planar
allocation, without an assumed component-energy identity. -/
theorem planarHistory_copyHistory_componentExcess
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)
    (C : h.overlapGraph.ConnectedComponent) :
    sosComponentTotalExcess (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) =
      h.componentExcess C := by
  let g := planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj
  rw [sosComponentTotalExcess_eq_historyComponentExcess]
  unfold historyComponentExcess SosLocalPlanarHistory.componentExcess
  rw [← g.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  change (if g d ∈ (g.connectedComponentEquiv C).supp then
    historyDefectExcess _ (g d) else 0) = _
  have hm : g d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  simp only [hm]
  split_ifs
  · exact planarHistory_copyHistory_defectExcess φ hφ S T hS hST hT hnb V hSV hstar hV h d
  · rfl

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual carrier and test transport

These are construction lemmas for §3.2.3 [`sec:sos-positive-expansion`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]; §3.2.5 [`sec:sos-mixed-coefficients`]. They are not declarations of the complete
 source node. Statements below are verbatim in their enclosing
namespace and section-variable context.

* Reference quantifiers: `n Θ₁ Θ₂`, `φ`, `hφ` retain the actual period
 lattice and monotone original reference.
* History quantifiers: `h` is the complete unordered planar two-stage
 history; `C` is its actual base overlap component. Outer and inner
 indices retain their actual owner, slot, face normal and stage reference.
* Construction geometry: finite modification windows, adjacent-cube
 embedding, transverse support buffers and footprint injectivity are
 explicit helper inputs. They must be derived from source smallness
 before use in the node; no source node receives these as extra premises.
* Energy clause: isolated energies use the full physical bond sum and
 the actual intermediate inner reference, as required.
* Face and slice clauses: image equalities use complete oriented face
 orbits and actual quotient lozenges. Nonempty incidence carriers discard
 precisely the empty slices; they retain repeated owner incidences.
* Branch clauses: `β` and `L` are the displayed scale parameters; where
 required, `hL` is exactly the source long-row regime `1 < L`.
* Tube clause: closure is the actual positive-area tiling closure of
 the union of open balls around the full center tile carrier.
* Every equivalence or equality below states its complete conclusion in
 the displayed codomain or equation. Auxiliary image/embedding hypotheses
 are construction dependencies, not unproved source-result assumptions.

### `planarHistory_copyHistory_defectExcess`

```lean
theorem planarHistory_copyHistory_defectExcess (d: h.Defect):
 historyDefectExcess (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_defectEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h d) = h.defectExcess d
```

### `planarHistory_copyHistory_componentExcess`

```lean
theorem planarHistory_copyHistory_componentExcess
 (hinj: Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)
 (C: h.overlapGraph.ConnectedComponent):
 sosComponentTotalExcess (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) =
 h.componentExcess C
```

-/
