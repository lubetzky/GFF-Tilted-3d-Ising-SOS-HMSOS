-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.CarriedFootprintConnected
public import TiltedIsing.Impl.Interface.CompleteHistory
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport

/-! # Connected footprints of three-step interface components

See the proof of Lemma 3.24 [`lem:interface-components`]. The lower assigned patches are the carried history
footprints; the third-stage patches use the original monotone reference.
Their union along the actual overlap graph is connected by paths inside
the footprint. Distinct groups have disjoint triangle supports.
-/

public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every base object has a connected assigned patch, read on the original
reference on the physical quotient (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBaseAssignedFootprint_quotientConnected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (d : InterfaceBaseObject X.lower X.verticalDefects) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceBaseAssignedFootprint X.lower X.verticalDefects d)).Connected := by
  cases d with
  | inl C => exact historyFootprint_quotientConnected X.lower C
  | inr d =>
    exact interfaceThirdAssignedFootprint_quotientConnected X.lower d.val
      (X.verticalNonempty d.val d.property)

/-- A base component's paths stay inside its actual union footprint. -/
theorem interfaceBaseFootprint_quotientConnected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).Connected := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  have hc := componentFootprint_connected_of_assigned
    (interfaceBaseOverlapGraph X.lower X.verticalDefects)
    (fun d => quotientOrientedFace Q '' interfaceBaseAssignedFootprint X.lower X.verticalDefects d)
    (quotientPhysicalFaceGraph Q) (interfaceBaseAssignedFootprint_quotientConnected X)
    (fun {a b} hab => by
      obtain ⟨q,hqa,hqb⟩ := hab.2
      exact ⟨quotientOrientedFace Q q, ⟨q,hqa,rfl⟩, ⟨q,hqb,rfl⟩⟩) C
  change ((quotientPhysicalFaceGraph Q).induce
    (quotientOrientedFace Q '' ⋃ d ∈ C.supp,
      interfaceBaseAssignedFootprint X.lower X.verticalDefects d)).Connected
  rw [Set.image_iUnion₂]
  exact hc

/-- `lem:interface-components#connected-footprints`, the proof of Lemma 3.24 [`lem:interface-components`]:
lower and third-stage assigned footprints and their overlap-component
unions are connected, and distinct components have disjoint triangle supports. -/
theorem interfaceComponents_connectedFootprints
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceBaseAssignedFootprint X.lower X.verticalDefects d)).Connected) ∧
    (∀ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).Connected) ∧
    (∀ C D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent, C ≠ D →
      Disjoint (projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)
        (projectedFootprintTriangleSupport
          (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1)) :=
  ⟨interfaceBaseAssignedFootprint_quotientConnected X,
    interfaceBaseFootprint_quotientConnected X,
    interfaceBaseFootprintComponents_triangleSupportDisjoint X.lower X.verticalDefects⟩

end TiltedIsing.Impl.Interface

/-!
## Statement

```lean
theorem interfaceComponents_connectedFootprints
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceBaseAssignedFootprint X.lower X.verticalDefects d)).Connected) ∧
    (∀ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).Connected) ∧
    (∀ C D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent, C ≠ D →
      Disjoint (projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)
        (projectedFootprintTriangleSupport
          (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1))
```

* Source admissible three-step history: `X : CompleteInterfaceHistory ...`; reference and periods are implicit.
* Lower carried footprints and third-stage two-square footprints: the two summands of `InterfaceBaseObject`, quantified by the first `∀ d`.
* Connectedness of each assigned footprint: the first connectedness clause in its induced physical quotient graph.
* Connected union along each overlap component: the second `∀ C` and its connectedness clause.
* Distinct overlap components: `∀ C D, C ≠ D` in the last clause.
* Disjoint triangle supports: the final `Disjoint` of the existing common-lift triangle supports, with source common-lift convention Definition 3.14 [`def:history-footprint`].
* Periodicity and paths inside the footprint: each graph is induced on the physical quotient image; wrapped and full-torus supports are included.
* No extra geometric hypothesis, activity estimate or numerical constant occurs.
-/
