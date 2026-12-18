-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
public import TiltedIsing.Impl.Interface.BaseComponents

/-! # Disjoint triangle supports of actual history components

The bridge from disjoint reference plaquettes to disjoint triangle supports
at Lemma 3.16 [`lem:sos-carried-components`]; the proof of Lemma 3.24 [`lem:interface-components`] uses the uniqueness of the
matching edge incident to a honeycomb triangle. All edges and vertices below
are those of the honeycomb; no additional lozenge carrier is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Triangle support of the projected plaquettes of a footprint (Lemma 3.16 [`lem:sos-carried-components`]).
For the common-lift convention this is the entire lifted support; the periodic
footprints and their triangles are retained throughout, including wrapped supports. -/
def projectedFootprintTriangleSupport (P : Set OrientedReferenceFace) : Set HexVertex :=
  {v | ∃ q ∈ P, v = (plaquetteEdge q.1.1 q.1.2).1 ∨
    v = (plaquetteEdge q.1.1 q.1.2).2}

/-- A periodic final monotone reference satisfies the projection theorem's
coordinatewise monotonicity convention. -/
theorem periodicReference_monotone3 {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) : Monotone3 φ.1 := by
  intro c i hc
  have hle : φ.1 c ≤ φ.1 (c - TiltedIsing.unitVec i) := by
    fin_cases i
    · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] using
        hφ.1 (c - TiltedIsing.unitVec 0)
    · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] using
        hφ.2.1 (c - TiltedIsing.unitVec 1)
    · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] using
        hφ.2.2 (c - TiltedIsing.unitVec 2)
  cases hv : φ.1 (c - TiltedIsing.unitVec i) with
  | true => rfl
  | false => exact False.elim ((by decide : ¬ ((true : Bool) ≤ false))
      (by simpa [hc, hv] using hle))

/-- On the final monotone tiling, disjoint oriented face sets have disjoint triangle
supports: two tiles meeting the same triangle must be the same matching edge. -/
theorem referenceFootprints_triangleSupport_disjoint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P Q : Set OrientedReferenceFace)
    (hP : P ⊆ orientedReferenceFaces φ.1) (hQ : Q ⊆ orientedReferenceFaces φ.1)
    (hPQ : Disjoint P Q) :
    Disjoint (projectedFootprintTriangleSupport P) (projectedFootprintTriangleSupport Q) := by
  obtain ⟨M, hM⟩ := φ.property
  have hm := (monotoneSurface_isPerfectMatching φ.1 (periodicReference_monotone3 φ hφ)
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM)).2
  apply Set.disjoint_left.mpr
  rintro v ⟨q, hq, hvq⟩ ⟨r, hr, hvr⟩
  have hpq := orientedReferenceFace_positive_of_monotone φ.1 hφ q (hP hq)
  have hpr := orientedReferenceFace_positive_of_monotone φ.1 hφ r (hQ hr)
  obtain ⟨e, _, hu⟩ := hm.2 v
  have heq : plaquetteEdge q.1.1 q.1.2 = e :=
    hu _ ⟨⟨⟨q.1, hpq.2⟩, rfl⟩, hvq⟩
  have her : plaquetteEdge r.1.1 r.1.2 = e :=
    hu _ ⟨⟨⟨r.1, hpr.2⟩, rfl⟩, hvr⟩
  have hqr := orientedReferenceFaces_projection_injOn φ hφ (hP hq) (hQ hr)
    (heq.trans her.symm)
  exact Set.disjoint_left.mp hPQ hq (hqr.symm ▸ hr)

/-- `lem:sos-carried-components#triangle-support-disjointness`, Lemma 3.16 [`lem:sos-carried-components`]; the proof of Lemma 3.16 [`lem:sos-carried-components`]: distinct actual two-step history components have disjoint triangle
supports on the final tiling. Faces and supports use the source's common-lift convention. -/
theorem sosCarriedComponents_triangleSupportDisjoint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C D : (historyOverlapGraph h).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (projectedFootprintTriangleSupport (historyFootprint h C))
      (projectedFootprintTriangleSupport (historyFootprint h D)) :=
  referenceFootprints_triangleSupport_disjoint φ hφ _ _
    (historyFootprint_subset h C) (historyFootprint_subset h D)
    (historyFootprint_disjoint h C D hne)

/-- Distinct base overlap components share no oriented reference face. -/
theorem interfaceBaseFootprintComponents_disjoint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (C D : (interfaceBaseOverlapGraph h F).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (interfaceBaseFootprintComponents h F C).1
      (interfaceBaseFootprintComponents h F D).1 := by
  apply Set.disjoint_left.mpr
  intro q hqC hqD
  obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp hqC
  obtain ⟨b, hb, hqb⟩ := Set.mem_iUnion₂.mp hqD
  have hab : a ≠ b := by
    intro he
    subst b
    exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff D a).mp hb))
  have hadj : (interfaceBaseOverlapGraph h F).Adj a b := ⟨hab, q, hqa, hqb⟩
  have hbC := C.mem_supp_of_adj_mem_supp ha hadj
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C b).mp hbC).symm.trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff D b).mp hb))

/-- Triangle-support clause of `lem:interface-components#connected-footprints`,
the proof of Lemma 3.24 [`lem:interface-components`], without assuming the separate connectedness assertion. -/
theorem interfaceBaseFootprintComponents_triangleSupportDisjoint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (C D : (interfaceBaseOverlapGraph h F).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (projectedFootprintTriangleSupport (interfaceBaseFootprintComponents h F C).1)
      (projectedFootprintTriangleSupport (interfaceBaseFootprintComponents h F D).1) :=
  referenceFootprints_triangleSupport_disjoint φ hφ _ _
    (interfaceBaseFootprintComponents_subset h F C)
    (interfaceBaseFootprintComponents_subset h F D)
    (interfaceBaseFootprintComponents_disjoint h F C D hne)

end TiltedIsing.Impl.Interface

/-!
## `lem:sos-carried-components#triangle-support-disjointness`

```lean
theorem sosCarriedComponents_triangleSupportDisjoint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C D : (historyOverlapGraph h).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (projectedFootprintTriangleSupport (historyFootprint h C))
      (projectedFootprintTriangleSupport (historyFootprint h D))
```

* Two-step history: `h`, with implicit final periodic monotone reference `φ hφ`.
* Every pair of distinct actual history components: `C D hne`.
* Their reference footprints: `historyFootprint h C` and `historyFootprint h D`.
* Disjoint triangle supports on the final tiling: the `Disjoint` conclusion on `projectedFootprintTriangleSupport`.
* Common-lift convention of Definition 3.14 [`def:history-footprint`]: the footprint sets keep all lifted faces and occupied-side labels. Projection uses the existing honeycomb vertices and `plaquetteEdge`.
* Matching uniqueness, reference containment and nonfolding are proved, not supplied as premises.
-/
