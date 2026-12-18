-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceChanges

/-! # Actual periodic family members of copied planar histories

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Explicit member equivalences identify the raw
copied source families, including the outer unchanged-reference cast.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Identifying equal stage references preserves the actual family members. -/
def planarHistory_rebasedFamilyMembers {i : Fin 3} {τ ρ σ : Cube → Bool}
    (he : τ = ρ) (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) :
    ↥F.defects ≃ ↥(F.rebase he).defects := by
  cases he
  exact Equiv.refl _

/-- A reference-proof cast leaves each physical candidate configuration unchanged. -/
theorem planarHistory_rebasedFamilyMembers_configuration {i : Fin 3} {τ ρ σ : Cube → Bool}
    (he : τ = ρ) (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) (d : ↥F.defects) :
    (planarHistory_rebasedFamilyMembers he F d).1.configuration = d.1.configuration := by
  cases he
  rfl

/-- A reference-proof cast leaves the actual transverse quotient support unchanged. -/
theorem planarHistory_rebasedFamilyMembers_support {i : Fin 3} {τ ρ σ : Cube → Bool}
    (he : τ = ρ) (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) (d : ↥F.defects) :
    (planarHistory_rebasedFamilyMembers he F d).1.support = d.1.support := by
  cases he
  rfl

section Geometry
variable (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint i '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (F : Finset (SosLocalPlanarDefect i φ S τ))

/-- Actual raw copied candidates are in bijection with the planar family,
without the intermediate localized-periodic subtype in the result. -/
def planarHistory_copiedFamilyMembers :
    ↥F ≃ ↥(sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F) :=
  Equiv.ofBijective
    (fun d => ⟨sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ d.1,
      (sosSmallLocality_mem_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F _).mpr
        ⟨d.1, d.2, rfl⟩⟩)
    ⟨fun a b he => Subtype.ext (sosSmallLocality_copyDefect_injective i φ hφ S T hS hST hT hnb
      V hSV hV τ (congrArg Subtype.val he)), by
      rintro ⟨d, hd⟩
      obtain ⟨a, ha, rfl⟩ :=
        (sosSmallLocality_mem_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F _).mp hd
      exact ⟨⟨a, ha⟩, rfl⟩⟩

/-- The member's actual quotient support is the image of its whole planar
support, with the entire sorting fiber copied at once. -/
theorem planarHistory_copiedFamilyMembers_support (d : ↥F) :
    (planarHistory_copiedFamilyMembers i φ hφ S T hS hST hT hnb V hSV hstar hV τ F d).1.support =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i d.1.1.1 τ.1 := rfl

/-- The member's full actual periodic spin field is exactly its physical
period copy, rather than a chosen representative of a finite slice. -/
theorem planarHistory_copiedFamilyMembers_configuration (d : ↥F) :
    (planarHistory_copiedFamilyMembers i φ hφ S T hS hST hT hnb V hSV hstar hV τ F d).1.configuration =
      fun c => (LocalCopy.copy _ _ S d.1.1).1 (QuotientAddGroup.mk c) := rfl

end Geometry

section HistoryGeometry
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

/-- The copied source history's actual outer family is in bijection with
its planar family, including the unchanged-reference identification. -/
def planarHistory_copyHistory_outerMembers :
    h.OuterDefect ≃ HistoryOuterDefect
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 := by
  let O := sosSmallLocality_copyFamilyPatch 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.intermediate
    h.outerDefects h.outerSeparated h.outerPatch
  change h.OuterDefect ≃ ↥(O.rebase (sosSmallLocality_copy_baseState φ S)).defects
  exact (planarHistory_copiedFamilyMembers 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.outerDefects).trans
    (planarHistory_rebasedFamilyMembers (sosSmallLocality_copy_baseState φ S) O)

/-- The copied source history's actual inner family is in bijection with
its planar family at the copied actual intermediate reference. -/
def planarHistory_copyHistory_innerMembers :
    h.InnerDefect ≃ HistoryInnerDefect
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 :=
  planarHistory_copiedFamilyMembers 1 φ hφ S T hS hST hT (hnb 2)
    (V 1) (hSV 1) (hstar 1) (hV 1) h.intermediate h.innerDefects

/-- The actual copied history keeps the stage label on every candidate. -/
def planarHistory_copyHistory_defectEquiv :
    h.Defect ≃ HistoryDefect
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 :=
  Equiv.sumCongr
    (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h)
    (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h)

/-- The actual copied outer support is precisely the projected planar support. -/
theorem planarHistory_copyHistory_outer_support (a : h.OuterDefect) :
    (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.support =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
        axisDefectSupport 0 a.1.1.1 φ.1 := by
  let O := sosSmallLocality_copyFamilyPatch 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.intermediate
    h.outerDefects h.outerSeparated h.outerPatch
  let e := planarHistory_copiedFamilyMembers 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.outerDefects
  exact (planarHistory_rebasedFamilyMembers_support (sosSmallLocality_copy_baseState φ S) O (e a)).trans
    (planarHistory_copiedFamilyMembers_support 0 φ hφ S T hS hST hT (hnb 2)
      (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.outerDefects a)

/-- The actual copied inner support retains its actual intermediate reference. -/
theorem planarHistory_copyHistory_inner_support (g : h.InnerDefect) :
    (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g).1.support =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) ''
        axisDefectSupport 1 g.1.1.1 h.intermediate.1 := rfl

/-- The actual copied outer configuration is the full periodic spin copy. -/
theorem planarHistory_copyHistory_outer_configuration (a : h.OuterDefect) :
    (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.configuration =
      fun c => (LocalCopy.copy _ _ S a.1.1).1 (QuotientAddGroup.mk c) := by
  let O := sosSmallLocality_copyFamilyPatch 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.intermediate
    h.outerDefects h.outerSeparated h.outerPatch
  let e := planarHistory_copiedFamilyMembers 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.outerDefects
  exact (planarHistory_rebasedFamilyMembers_configuration (sosSmallLocality_copy_baseState φ S) O (e a)).trans
    (planarHistory_copiedFamilyMembers_configuration 0 φ hφ S T hS hST hT (hnb 2)
      (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.outerDefects a)

/-- The actual copied inner configuration is the full periodic spin copy. -/
theorem planarHistory_copyHistory_inner_configuration (g : h.InnerDefect) :
    (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g).1.configuration =
      fun c => (LocalCopy.copy _ _ S g.1.1).1 (QuotientAddGroup.mk c) := rfl

end HistoryGeometry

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

### `planarHistory_rebasedFamilyMembers`

```lean
def planarHistory_rebasedFamilyMembers {i: Fin 3} {τ ρ σ : Cube → Bool}
 (he: τ = ρ) (F: SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ):
 ↥F.defects ≃ ↥(F.rebase he).defects
```

### `planarHistory_rebasedFamilyMembers_configuration`

```lean
theorem planarHistory_rebasedFamilyMembers_configuration {i: Fin 3} {τ ρ σ : Cube → Bool}
 (he: τ = ρ) (F: SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) (d: ↥F.defects):
 (planarHistory_rebasedFamilyMembers he F d).1.configuration = d.1.configuration
```

### `planarHistory_rebasedFamilyMembers_support`

```lean
theorem planarHistory_rebasedFamilyMembers_support {i: Fin 3} {τ ρ σ : Cube → Bool}
 (he: τ = ρ) (F: SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) (d: ↥F.defects):
 (planarHistory_rebasedFamilyMembers he F d).1.support = d.1.support
```

### `planarHistory_copiedFamilyMembers`

```lean
def planarHistory_copiedFamilyMembers:
 ↥F ≃ ↥(sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F)
```

### `planarHistory_copiedFamilyMembers_support`

```lean
theorem planarHistory_copiedFamilyMembers_support (d: ↥F):
 (planarHistory_copiedFamilyMembers i φ hφ S T hS hST hT hnb V hSV hstar hV τ F d).1.support =
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
 axisDefectSupport i d.1.1.1 τ.1
```

### `planarHistory_copiedFamilyMembers_configuration`

```lean
theorem planarHistory_copiedFamilyMembers_configuration (d: ↥F):
 (planarHistory_copiedFamilyMembers i φ hφ S T hS hST hT hnb V hSV hstar hV τ F d).1.configuration =
 fun c => (LocalCopy.copy _ _ S d.1.1).1 (QuotientAddGroup.mk c)
```

### `planarHistory_copyHistory_outerMembers`

```lean
def planarHistory_copyHistory_outerMembers:
 h.OuterDefect ≃ HistoryOuterDefect
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
```

### `planarHistory_copyHistory_innerMembers`

```lean
def planarHistory_copyHistory_innerMembers:
 h.InnerDefect ≃ HistoryInnerDefect
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
```

### `planarHistory_copyHistory_defectEquiv`

```lean
def planarHistory_copyHistory_defectEquiv:
 h.Defect ≃ HistoryDefect
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
```

### `planarHistory_copyHistory_outer_support`

```lean
theorem planarHistory_copyHistory_outer_support (a: h.OuterDefect):
 (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.support =
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
 axisDefectSupport 0 a.1.1.1 φ.1
```

### `planarHistory_copyHistory_inner_support`

```lean
theorem planarHistory_copyHistory_inner_support (g: h.InnerDefect):
 (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g).1.support =
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) ''
 axisDefectSupport 1 g.1.1.1 h.intermediate.1
```

### `planarHistory_copyHistory_outer_configuration`

```lean
theorem planarHistory_copyHistory_outer_configuration (a: h.OuterDefect):
 (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.configuration =
 fun c => (LocalCopy.copy _ _ S a.1.1).1 (QuotientAddGroup.mk c)
```

### `planarHistory_copyHistory_inner_configuration`

```lean
theorem planarHistory_copyHistory_inner_configuration (g: h.InnerDefect):
 (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g).1.configuration =
 fun c => (LocalCopy.copy _ _ S g.1.1).1 (QuotientAddGroup.mk c)
```

-/
