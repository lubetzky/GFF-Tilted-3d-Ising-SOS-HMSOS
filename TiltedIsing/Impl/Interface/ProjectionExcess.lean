-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionExcessPeriodic
public import TiltedIsing.Impl.Interface.ProjectionReferenceArea

/-! # Excess bounds projected changes outside a footprint

Lemma 3.29 [`lem:interface-perturbed-projection-excess`].
Both the periodic clause with numerical sector area `N₀` and the
finite-modification planar clause are included in one source declaration.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

/-- Lemma 3.29 [`lem:interface-perturbed-projection-excess`]:
projected changed triangles outside a pattern containing every removed
oriented reference face are bounded by the actual excess. -/
theorem interfaceProjectionExcess :
    (∀ {n Θ₁ Θ₂ : ℕ+} (L reference : PeriodicTorusSurface n Θ₁ Θ₂)
      (href : IsMonotoneSurface reference.1)
      (P : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      interfaceQuotientFaces n Θ₁ Θ₂ reference.1 \
        interfaceQuotientFaces n Θ₁ Θ₂ L.1 ⊆ P →
      (((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | L.1 c ≠ reference.1 c}) \
          interfaceQuotientPatternTriangles P).ncard : ℤ) ≤
        (TiltedIsing.isingEnergy n L.1 : ℤ) - torusArea n Θ₁ Θ₂) ∧
    (∀ (reference : Cube → Bool) (L : FinitePlaneInterfaceModification reference)
      (href : Monotone3 reference) (hends : ∀ i : Fin 3, HasFiberEnds i reference)
      (P : Set OrientedReferenceFace),
      orientedReferenceFaces reference \ orientedReferenceFaces L.1 ⊆ P →
      ((projectCubeSet {c | L.1 c ≠ reference c} \
        projectedFootprintTriangleSupport P).ncard : ℤ) ≤ interfacePlaneRelativeArea L) := by
  constructor
  · intro n Θ₁ Θ₂ L reference href P hremoved
    have h := interfaceProjectionExcess_periodicRelative L reference href P hremoved
    rwa [interfaceMonotoneReference_area reference href] at h
  · exact interfaceProjectionExcess_plane

end TiltedIsing.Impl.Interface

/-!
## `lem:interface-perturbed-projection-excess`

```lean
theorem interfaceProjectionExcess :
    (∀ {n Θ₁ Θ₂ : ℕ+} (L reference : PeriodicTorusSurface n Θ₁ Θ₂)
      (href : IsMonotoneSurface reference.1)
      (P : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      interfaceQuotientFaces n Θ₁ Θ₂ reference.1 \
        interfaceQuotientFaces n Θ₁ Θ₂ L.1 ⊆ P →
      (((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | L.1 c ≠ reference.1 c}) \
          interfaceQuotientPatternTriangles P).ncard : ℤ) ≤
        (TiltedIsing.isingEnergy n L.1 : ℤ) - torusArea n Θ₁ Θ₂) ∧
    (∀ (reference : Cube → Bool) (L : FinitePlaneInterfaceModification reference)
      (href : Monotone3 reference) (hends : ∀ i : Fin 3, HasFiberEnds i reference)
      (P : Set OrientedReferenceFace),
      orientedReferenceFaces reference \ orientedReferenceFaces L.1 ⊆ P →
      ((projectCubeSet {c | L.1 c ≠ reference c} \
        projectedFootprintTriangleSupport P).ncard : ℤ) ≤ interfacePlaneRelativeArea L)
```

* Periodic interface with fixed spins outside a finite tilted band:
  `L : PeriodicTorusSurface n Θ₁ Θ₂`, retaining the actual spin function
  and existence of a finite band; there is no no-bubble hypothesis.
* Monotone reference in the same homology class: `reference` has the
  same three physical period parameters, and `href` states monotonicity.
* Every pattern containing removed oriented reference faces:
  `P` and the set-inclusion premise immediately following it. The proof
  actually holds for arbitrary larger face-orbit sets, so no connectedness
  or reference-containment premise is needed.
* Actual changed cubes Ω: the literal spin-disagreement set in each clause.
* ΥΩ counts elementary triangles: `projectCubeSet` followed by `quotientHex`
  in the periodic clause; no boundaries or continuous area approximations.
* S(P): `interfaceQuotientPatternTriangles P` on the physical quotient;
  `projectedFootprintTriangleSupport P` in the plane.
* Periodic conclusion: `ncard` outside S(P) is at most the frozen
  `isingEnergy` minus `torusArea = n(n+Θ₁+Θ₂)`, the numerical `N₀`.
  `interfaceMonotoneReference_area` proves that the reference has this
  area at every finite band cutoff, not only at the image-law cutoff.
* The same bound for finite modifications in the plane: the second
  universal clause, using the actual finite spin-disagreement carrier.
* Relative planar area: `interfacePlaneRelativeArea`, the finite sum of
  actual unsigned face-indicator differences. Its equality to twice the
  actual negative-face count is proved, not assumed.
* Quantifier order: periods, interface, reference, its monotonicity,
  pattern, and its removed-face condition precede the conclusion; the
  planar alternative has its corresponding independent universal binders.
* Constant scope: no constants, extra numerical premises, assumed flux,
  assumed incidence identities, or truncation cutoffs occur.
-/
