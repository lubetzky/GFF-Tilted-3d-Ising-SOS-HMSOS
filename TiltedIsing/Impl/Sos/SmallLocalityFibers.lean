-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityMonotonicity
public import TiltedIsing.Impl.Sos.SmallLocalityPhysicalCopy
public import TiltedIsing.Impl.Sos.AxisQuotientBridge

/-! # Whole sorting fibers in an embedded transverse patch

See the proof of Lemma 4.13 [`lem:sos-small-locality`]: heights on an individual sorting line need not lie in a
bounded interval. Transverse injectivity nevertheless embeds the ENTIRE
cylinder, so copying preserves the whole binary sequence and its charge.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Physical quotient projection restricted to all sorting lines above a
transverse set. No bound on the sorting coordinate is imposed. -/
theorem sosSmallLocality_cylinderEmbedding (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (axisPlanePoint i ⁻¹' V) := by
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  have hproj : axisPeriodMap n Θ₁ Θ₂ i p = axisPlanePoint i x - axisPlanePoint i y := by
    change axisProjection i (physicalPeriods n Θ₁ Θ₂ p) = _
    rw [hp, map_sub]
    rfl
  have hq : (QuotientAddGroup.mk (axisPlanePoint i x) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i y) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr ⟨p, hproj⟩
  have hv := hV hx hy hq
  have hp0 : p = 0 := axisPeriodMap_injective n Θ₁ Θ₂ i (by
    rw [hproj, hv, sub_self, map_zero])
  have hzero : x - y = 0 := by simpa [hp0] using hp.symm
  exact sub_eq_zero.mp hzero

/-- Replacing a sorting coordinate does not change the transverse square. -/
theorem axisPlanePoint_setCubeCoord (i : Fin 3) (c : Cube) (z : ℤ) :
    axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c := by
  fin_cases i <;> rfl

/-- Copying agrees on a complete sorting line, including arbitrarily distant
transitions. The hypothesis is transverse injectivity, not a height cutoff. -/
theorem sosSmallLocality_copy_fiber (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube) (hc : axisPlanePoint i c ∈ V) :
    fiber i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c =
      fiber i σ.1 c := by
  funext z
  exact LocalCopy.copy_on_neighborhood _ f S hSV
    (sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV) σ
    (by simpa only [Set.mem_preimage, axisPlanePoint_setCubeCoord] using hc)

/-- The charge of every affected or boundary sorting line is preserved exactly
by copying. No finiteness or transition-height premise is necessary. -/
theorem sosSmallLocality_copy_charge (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube) (hc : axisPlanePoint i c ∈ V) :
    charge (fiber i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c) =
      charge (fiber i σ.1 c) :=
  congrArg charge (sosSmallLocality_copy_fiber n Θ₁ Θ₂ i f S V hSV hV σ c hc)

/-- Sorting the copied state gives the same reference spin on every sorting
line in the transverse patch. -/
theorem sosSmallLocality_copy_tetris (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube) (hc : axisPlanePoint i c ∈ V) :
    tetris i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c =
      tetris i σ.1 c := by
  unfold tetris sorted
  rw [sosSmallLocality_copy_charge n Θ₁ Θ₂ i f S V hSV hV σ c hc]

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `sosSmallLocality_cylinderEmbedding`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_cylinderEmbedding (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (axisPlanePoint i ⁻¹' V)
```

### `axisPlanePoint_setCubeCoord`

Lean statement, verbatim:

```lean
theorem axisPlanePoint_setCubeCoord (i : Fin 3) (c : Cube) (z : ℤ) :
    axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c
```

### `sosSmallLocality_copy_fiber`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_fiber (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube) (hc : axisPlanePoint i c ∈ V) :
    fiber i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c =
      fiber i σ.1 c
```

### `sosSmallLocality_copy_charge`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_charge (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube) (hc : axisPlanePoint i c ∈ V) :
    charge (fiber i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c) =
      charge (fiber i σ.1 c)
```

### `sosSmallLocality_copy_tetris`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_tetris (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube) (hc : axisPlanePoint i c ∈ V) :
    tetris i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c =
      tetris i σ.1 c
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
