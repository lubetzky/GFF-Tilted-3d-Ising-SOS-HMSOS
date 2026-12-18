-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFibers

/-! # Exact transverse supports under physical copying

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The transverse support is the projection of the actual
changed cubes, so a copied state has precisely the projected support of the
lifted state. These are equalities on the full carriers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A transverse fiber differs exactly when it contains a changed cube. -/
theorem axisDefectSupport_eq_changedCube_image (i : Fin 3) (σ φ : Cube → Bool) :
    axisDefectSupport i σ φ = axisPlanePoint i '' {c | σ c ≠ φ c} := by
  ext v
  constructor
  · intro hv
    have hn : ∃ z, axisDefectSupport.axisFiber i σ v z ≠
        axisDefectSupport.axisFiber i φ v z := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨z, hz⟩ := hn
    refine ⟨setCubeCoord (axisDefectSupport.axisFiberBase i v) i z, hz, ?_⟩
    fin_cases i <;> rfl
  · rintro ⟨c, hc, rfl⟩ he
    have hz := congrFun he (cubeCoord c i)
    exact hc (by fin_cases i <;> exact hz)

/-- Equal physical cube classes have equal transverse classes in every
sorting direction. -/
theorem physicalQuotient_eq_implies_axisQuotient_eq
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (x y : Cube)
    (hxy : (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (axisPlanePoint i x) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i y) := by
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨p, ?_⟩
  change axisProjection i (physicalPeriods n Θ₁ Θ₂ p) = _
  rw [hp, map_sub]
  rfl

/-- The actual changed-fiber support of the copied configuration is exactly
the quotient image of the planar changed-fiber support. -/
theorem sosSmallLocality_copy_axisDefectSupport
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube)
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i
          (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
          (fun c => f (QuotientAddGroup.mk c)) =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i σ.1 (fun c => f (QuotientAddGroup.mk c)) := by
  rw [axisDefectSupport_eq_changedCube_image, axisDefectSupport_eq_changedCube_image]
  ext q
  constructor
  · rintro ⟨v, ⟨c, hc, rfl⟩, rfl⟩
    have hs := LocalCopy.copy_disagreement_support _ f S hS σ
    have hm : (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
          {x | σ.1 x ≠ f (QuotientAddGroup.mk x)} := by
      rw [← hs]
      exact hc
    obtain ⟨x, hx, he⟩ := hm
    exact ⟨axisPlanePoint i x, ⟨x, hx, rfl⟩,
      physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ i x c he⟩
  · rintro ⟨v, ⟨c, hc, rfl⟩, rfl⟩
    have hcs : c ∈ S := by
      by_contra hn
      exact hc (σ.2 c hn)
    refine ⟨axisPlanePoint i c, ⟨c, ?_, rfl⟩, rfl⟩
    change (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c) ≠ f (QuotientAddGroup.mk c)
    rwa [LocalCopy.copy_on_patch _ f S hS σ hcs]

/-- On the embedded sheet even the unprojected fiber-support test agrees
literally, since every value of the line agrees. -/
theorem sosSmallLocality_copy_axisDefectSupport_on_patch
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (v : Square) (hv : v ∈ V) :
    v ∈ axisDefectSupport i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (fun c => f (QuotientAddGroup.mk c)) ↔
      v ∈ axisDefectSupport i σ.1 (fun c => f (QuotientAddGroup.mk c)) := by
  have he := sosSmallLocality_copy_fiber n Θ₁ Θ₂ i f S V hSV hV σ
    (axisDefectSupport.axisFiberBase i v)
    (by fin_cases i <;> exact hv)
  change (fiber i _ _ ≠ fiber i _ _) ↔ (fiber i _ _ ≠ fiber i _ _)
  rw [he]

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `axisDefectSupport_eq_changedCube_image`

Lean statement, verbatim:

```lean
theorem axisDefectSupport_eq_changedCube_image (i : Fin 3) (σ φ : Cube → Bool) :
    axisDefectSupport i σ φ = axisPlanePoint i '' {c | σ c ≠ φ c}
```

### `physicalQuotient_eq_implies_axisQuotient_eq`

Lean statement, verbatim:

```lean
theorem physicalQuotient_eq_implies_axisQuotient_eq
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (x y : Cube)
    (hxy : (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (axisPlanePoint i x) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i y)
```

### `sosSmallLocality_copy_axisDefectSupport`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_axisDefectSupport
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube)
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i
          (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
          (fun c => f (QuotientAddGroup.mk c)) =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i σ.1 (fun c => f (QuotientAddGroup.mk c))
```

### `sosSmallLocality_copy_axisDefectSupport_on_patch`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_axisDefectSupport_on_patch
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (v : Square) (hv : v ∈ V) :
    v ∈ axisDefectSupport i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (fun c => f (QuotientAddGroup.mk c)) ↔
      v ∈ axisDefectSupport i σ.1 (fun c => f (QuotientAddGroup.mk c))
```

Source correspondence for these helper declarations:

* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `n Θ₁ Θ₂` are the physical period data; `V`, `S`, `T`,
  their inclusions, injectivity and neighbor conditions describe an embedded
  sheet and its complete sorting cylinders. The uniform scale choice remains
  the proved `sosSmallLocality_chooseEta`; these helpers do not replace it.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `fiber`, `charge`, `HasFiberEnds` and `tetris` are the
  sorting definitions on their whole carriers. The copying map is
  `LocalCopy.copy`; its inverse is `LocalCopy.lift`. Every displayed equivalence
  is between these explicit maps, not a claim of equal cardinalities.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: retained coordinate monotonicities are `AntitoneIn`; both
  positive and negative boundary neighbors are included when this is needed.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `axisDefectSupport`, `axisReferenceFootprint`,
  `orientedReferenceFaces` and `IsReferencePlaquette` are the actual predicates. Graph isomorphisms retain adjacency; direction and orientation
  labels of faces and bonds are kept. Local bond sums count their displayed
  physical bonds; no equality with a global energy is asserted here.
* Scope: these are proof ingredients, not the `#lift-bijection` node. The
  history-family indexing, carried-face union, witness closure/enlargement
  tests and global excess identification still require assembly. In particular
  `SosLocalHistorySpinConstraints` names only the two sorting equations and
  retained monotonicities, not the complete source history carrier.

-/
