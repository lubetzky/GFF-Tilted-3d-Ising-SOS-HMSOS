-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.CompleteHistory
public import TiltedIsing.Impl.Interface.ComponentRestrictedPatch
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport
public import TiltedIsing.Impl.Interface.Projection

/-! # Expanded footprints of isolated base components

The definition at §3.3.6 [`sec:interface-perturbed-projected-history`] uses the same physical cube coordinates
at every stage. Isolation means retaining exactly one whole base overlap
group, repatching in stage order, and using the recomputed reference at
each subsequent step. These definitions impose no transition-height cutoff.
Admissibility of isolated histories is a separate independent-deletion
obligation; none is built into these reconstruction formulas as a premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The actual third-stage states in selected whole base groups,
the proof of Lemma 3.24 [`lem:interface-components`]; §3.3.6 [`sec:interface-perturbed-projected-history`]. -/
def interfaceRetainedVerticalDefects
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :=
  X.verticalDefects.filter fun d => ∃ hd : d ∈ X.verticalDefects,
    keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr ⟨d, hd⟩))

theorem interfaceRetainedVerticalDefects_separated
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    AxisDefectFamilySeparated (interfaceRetainedVerticalDefects X keep) := by
  intro d hd e he hne
  exact X.verticalSeparated d (Finset.mem_filter.mp hd).1
    e (Finset.mem_filter.mp he).1 hne

/-- The third-stage configuration reconstructed after whole-group
restriction, using the recomputed lower output as reference
(the proof of Lemma 3.24 [`lem:interface-components`]; §3.3.6 [`sec:interface-perturbed-projected-history`]). -/
def interfaceRestrictedInterface
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    Cube → Bool :=
  rebaseAxisDefectPatch (interfaceRetainedVerticalDefects X keep)
    (interfaceRetainedVerticalDefects_separated X keep)
    (interfaceRestrictedOutput X.lower X.verticalDefects keep)

/-- The reference tiling closure of a triangle set: a reference lozenge
is selected exactly when one of its two elementary triangle interiors
belongs to that set (§3.3.6 [`sec:interface-perturbed-projected-history`]). This uses the plaquette
projection, with the common-lift occupied-side label retained. -/
def interfaceReferenceTilingClosure (φ : Cube → Bool) (S : Set HexVertex) :
    Set OrientedReferenceFace :=
  {q | q ∈ orientedReferenceFaces φ ∧
    ∃ v ∈ projectedPlaquetteTriangles q.1, v ∈ S}

/-- `eq:interface-perturbed-expanded-footprint`, §3.3.6 [`sec:interface-perturbed-projected-history`].
For a base component, reconstruct its three configurations in isolation,
then close the union of its old support and all three changed-cube
projections in the final reference tiling. -/
def interfaceExpandedFootprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set OrientedReferenceFace :=
  let keep := fun D => D = C
  interfaceReferenceTilingClosure φ.1
    (projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ∪
      projectCubeSet {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
      projectCubeSet {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
      projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c})

/-- An old reference footprint is contained in its tiling closure. -/
theorem interfaceReferenceTilingClosure_old_subset
    (P : Set OrientedReferenceFace) (hP : P ⊆ orientedReferenceFaces φ.1) :
    P ⊆ interfaceReferenceTilingClosure φ.1 (projectedFootprintTriangleSupport P) := by
  intro q hq
  refine ⟨hP hq, (plaquetteEdge q.1.1 q.1.2).1, ?_, q, hq, Or.inl rfl⟩
  simp [projectedPlaquetteTriangles]

/-- Tiling closure is monotone in the projected region. -/
theorem interfaceReferenceTilingClosure_mono {S T : Set HexVertex} (hST : S ⊆ T) :
    interfaceReferenceTilingClosure φ.1 S ⊆ interfaceReferenceTilingClosure φ.1 T := by
  rintro q ⟨hq, v, hv, hS⟩
  exact ⟨hq, v, hv, hST hS⟩

/-- The expanded footprint contains the entire old footprint,
§3.3.6 [`sec:interface-perturbed-projected-history`]. -/
theorem interfaceExpandedFootprint_old_subset
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ⊆
      interfaceExpandedFootprint X C := by
  apply (interfaceReferenceTilingClosure_old_subset _
    (interfaceBaseFootprintComponents_subset X.lower X.verticalDefects C)).trans
  apply interfaceReferenceTilingClosure_mono
  intro v hv
  exact Or.inl (Or.inl (Or.inl hv))

/-- The expanded footprint remains a pattern of the final reference. -/
theorem interfaceExpandedFootprint_subset_reference
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceExpandedFootprint X C ⊆ orientedReferenceFaces φ.1 := fun _ hq => hq.1

end
end TiltedIsing.Impl.Interface

/-!
## `eq:interface-perturbed-expanded-footprint`

```lean
def interfaceExpandedFootprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set OrientedReferenceFace :=
  let keep := fun D => D = C
  interfaceReferenceTilingClosure φ.1
    (projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ∪
      projectCubeSet {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
      projectCubeSet {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
      projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c})
```

* Every base interface component: `X C`, with `C` an actual component of the base-overlap graph and `X` an actual complete history.
* Prescribed periods and monotone final reference: implicit `n Θ₁ Θ₂ φ hφ`.
* Isolated reconstruction: `keep D := D = C`. The retained outer/inner states are the finset filters by whole base groups; `interfaceRestrictedIntermediate` constructs H_C, `interfaceRestrictedOutput` constructs S_C using H_C as new reference, and `interfaceRestrictedInterface` constructs I_C using S_C as new reference. No independent-deletion conclusion is assumed as a field.
* Old footprint P_C: `(interfaceBaseFootprintComponents X.lower X.verticalDefects C).1`.
* Old triangle support S(P_C): `projectedFootprintTriangleSupport` of that footprint.
* Changed cubes Ω(H_C,φ), Ω(S_C,φ), Ω(I_C,φ): the three literal spin-disagreement sets in the union.
* Projection Υ: `projectCubeSet`, the six-boundary-face projection to elementary honeycomb triangles.
* Tiling closure in φ: `interfaceReferenceTilingClosure`, selecting reference faces exactly when one of their elementary triangles lies in that union.
* No transition-height bound is imposed. The representation keeps all common-lift faces; a finite quotient footprint is its physical-orbit image. Finiteness and isolated admissibility are subsequent obligations, not additional fields or premises in this definition.
* `interfaceExpandedFootprint_old_subset` proves P_C ⊆ Q_C; `interfaceExpandedFootprint_subset_reference` proves Q_C is a reference pattern. Connectedness and the 3E_C bound are not claimed here.

-/
