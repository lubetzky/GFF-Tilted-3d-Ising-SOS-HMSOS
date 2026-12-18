-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionRelativeArea

/-! # Projected excess for finite planar modifications

The planar clause of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. The local negative-face implication and
the signed relative-area identity are proved in the imported modules.
The periodic clause requires the corresponding physical-orbit identity
and is not asserted by this planar declaration.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

/-- Every actual plaquette projects onto two distinct elementary
triangles, the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. -/
theorem projectedPlaquetteTriangles_card (b : Bond) :
    (projectedPlaquetteTriangles b).card = 2 := by
  rcases b with ⟨c, i⟩
  fin_cases i <;>
    simp [projectedPlaquetteTriangles, plaquetteEdge, blackVertex, whiteVertex]

/-- The planar projected-excess bound, Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`].
All oriented reference faces removed by the finite modification must
belong to `P`. The bound uses the actual relative area, with no negative
face count or line-incidence identity among its premises. -/
theorem interfaceProjectionExcess_plane
    (reference : Cube → Bool) (L : FinitePlaneInterfaceModification reference)
    (href : Monotone3 reference) (hends : ∀ i : Fin 3, HasFiberEnds i reference)
    (P : Set OrientedReferenceFace)
    (hremoved : orientedReferenceFaces reference \ orientedReferenceFaces L.1 ⊆ P) :
    ((projectCubeSet {c | L.1 c ≠ reference c} \
      projectedFootprintTriangleSupport P).ncard : ℤ) ≤ interfacePlaneRelativeArea L := by
  let N := (interfaceNegativeFaces_finite L href).toFinset
  let T := N.biUnion projectedPlaquetteTriangles
  have hsub : projectCubeSet {c | L.1 c ≠ reference c} \
      projectedFootprintTriangleSupport P ⊆ (T : Set HexVertex) := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ :=
      interfaceProjectedChanges_subset_negativeFaces L.1 reference href hends P hremoved hq
    exact Finset.mem_biUnion.mpr ⟨b, (interfaceNegativeFaces_finite L href).mem_toFinset.mpr hb, hqb⟩
  have hcard : T.card ≤ 2 * N.card := by
    calc
      T.card ≤ ∑ b ∈ N, (projectedPlaquetteTriangles b).card := Finset.card_biUnion_le
      _ = 2 * N.card := by simp [projectedPlaquetteTriangles_card, Nat.mul_comm]
  have hc := (Set.ncard_le_ncard hsub (Finset.finite_toSet T)).trans
    (by simpa only [Set.ncard_coe_finset] using hcard)
  have hN : N.card = (interfaceNegativeFaces L.1).ncard :=
    (Set.ncard_eq_toFinset_card _ (interfaceNegativeFaces_finite L href)).symm
  rw [hN] at hc
  rw [interfacePlaneRelativeArea_eq_twice_negativeFaces L href]
  exact_mod_cast hc

end
end TiltedIsing.Impl.Interface

/-!
## Planar clause of `lem:interface-perturbed-projection-excess`

```lean
theorem interfaceProjectionExcess_plane
    (reference : Cube → Bool) (L : FinitePlaneInterfaceModification reference)
    (href : Monotone3 reference) (hends : ∀ i : Fin 3, HasFiberEnds i reference)
    (P : Set OrientedReferenceFace)
    (hremoved : orientedReferenceFaces reference \ orientedReferenceFaces L.1 ⊆ P) :
    ((projectCubeSet {c | L.1 c ≠ reference c} \
      projectedFootprintTriangleSupport P).ncard : ℤ) ≤ interfacePlaneRelativeArea L
```

* Every planar finite modification: `L`; its subtype property is precisely
  finiteness of the actual spin-disagreement set, not finiteness of a
  prescribed support or of a chosen height truncation.
* Monotone reference interface: `reference href hends`; `Monotone3`
  is coordinate monotonicity and `HasFiberEnds` states its occupied/vacant ends.
* Pattern containing every removed oriented reference face: `P hremoved`.
  The assertion holds even for a larger arbitrary face set, so reference
  containment and connectedness of `P` are unnecessary.
* Ω is the literal set `{c | L.1 c ≠ reference c}`.
* ΥΩ is `projectCubeSet`, using all six existing plaquette projections.
* S(P) is the existing `projectedFootprintTriangleSupport P`.
* Counting elementary triangles outside S(P): the left-hand `ncard`.
  Finiteness follows in the proof from the actual finite negative-face set.
* Relative area difference in the planar clause: `interfacePlaneRelativeArea L`,
  the finite sum of the difference of the two actual unoriented face indicators.
  `interfacePlaneRelativeArea_eq_twice_negativeFaces` proves its value;
  neither a flux equality nor an incidence count is a premise.
* No constants occur. No no-bubble or sorting-history premise is added.
* This is the planar clause only; the complete source node also needs
  its periodic clause and is not claimed by this declaration alone.

Compiled output (as a dependency of the quotient-spin target):

```text
'TiltedIsing.Impl.Interface.interfaceProjectionExcess_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
```
-/
