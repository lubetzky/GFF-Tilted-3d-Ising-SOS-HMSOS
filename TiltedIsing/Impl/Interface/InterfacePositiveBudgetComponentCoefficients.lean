-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsParent

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Positive coefficients of interface history components

The two positive sums from §3.3.3 [`sec:interface-components`]. A component is an
independently admissible complete history whose base objects all belong to its selected base
overlap component. A compatible collection is a finite family with pairwise disjoint projected
assigned footprints. Its energy is the sum of the allocated three-stage component excesses.
The carrier is unbounded in third-stage transition height: each complete history carries
existential slab witnesses, not one slab cutoff chosen from the reference surface.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The pair of complete-history positive sums `F^I_t(W)` and `c^I_t(P)` from
§3.3.3 [`sec:interface-components`]. The first coordinate sums over compatible finite
collections, including the empty collection; the second sums over independently admissible
histories with exactly one base component. Its summand uses the component's allocated excess,
including all three stages. -/
def interfacePositiveBudgetSingleComponentCoefficient (t : ℝ)
    (P : Set OrientedReferenceFace) : ℝ≥0∞ := by
  classical
  exact ∑' G : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
      interfaceProposedGroupFootprint G = P},
    ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1))

/-- The coefficient-level consequence of the parent locality clause. Its sum equality is the
exact-footprint restriction of the local encoding, with the Equiv and component energies recorded
in `interfaceComponents_parent`. -/
theorem interfacePositiveBudgetSingleComponentCoefficient_eq_of_localEncoding
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hψ : IsMonotoneSurface ψ.1}
    (t : ℝ) (P : Set OrientedReferenceFace)
    (hP : P.Nonempty ∧ ∀ q r, q ∈ P → r ∈ P → PatchFaceReach P q r)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    interfacePositiveBudgetSingleComponentCoefficient (φ := φ) (hφ := hφ) t P =
      interfacePositiveBudgetSingleComponentCoefficient (φ := ψ) (hφ := hψ) t P := by
  obtain ⟨_, _, _, hcoeff⟩ := (interfaceComponents_parent.{0}).2
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) t P hP
      (φ := φ) (ψ := ψ) hφ hψ hφP hψP
  unfold interfacePositiveBudgetSingleComponentCoefficient
  exact hcoeff

/-- The two positive complete-history sums from §3.3.3 [`sec:interface-components`].
The collection sum uses projected footprints in the finite physical quotient. The single-component
coefficient uses its full oriented common-lift footprint, retaining the prescribed period offsets. -/
def interfacePositiveBudgetComponentCoefficients (t : ℝ) :
    (Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → ℝ≥0∞) ×
      (Set OrientedReferenceFace → ℝ≥0∞) := by
  classical
  let InterfaceComponentAtom := @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
  let interfaceComponentProjectedFootprint (G : InterfaceComponentAtom) :
      Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceProposedGroupFootprint G
  let InterfaceCompatibleComponentCollection
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
    {S : Finset InterfaceComponentAtom //
      (∀ G ∈ S, interfaceComponentProjectedFootprint G ⊆ (W : Set _)) ∧
      (∀ G ∈ S, ∀ H ∈ S, G ≠ H → Disjoint
        (interfaceComponentProjectedFootprint G)
        (interfaceComponentProjectedFootprint H))}
  let interfaceComponentCollectionWeight (t : ℝ)
      (S : Finset InterfaceComponentAtom) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-t * ∑ G ∈ S, interfaceProposedGroupEnergy G))
  exact
    (fun W =>
      ∑' S : InterfaceCompatibleComponentCollection W,
        interfaceComponentCollectionWeight t S.1,
      fun P => interfacePositiveBudgetSingleComponentCoefficient (φ := φ) (hφ := hφ) t P)

end
end TiltedIsing.Impl.Interface

end

/-!
## `prop:interface-positive-budget#component-coefficients`

```lean
def interfacePositiveBudgetComponentCoefficients (t: ℝ):
 (Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → ℝ≥0∞) ×
 (Set OrientedReferenceFace → ℝ≥0∞)
```

* Inverse temperature `t`: the binder `t`.
* Fixed final monotone reference and prescribed periods: the implicit binders `n Θ₁ Θ₂ φ hφ`.
* Finite reference-plaquette set `W`: the argument of the first coordinate, a finite set in the
 physical quotient carrier.
* Compatible base-component collections in `W`: the summation carrier in that coordinate; every
 selected component has projected footprint in `W`, and distinct components have disjoint
 projected assigned footprints. The empty finite set is included.
* Weight `e^{-tE}` for each collection: `interfaceComponentCollectionWeight`, using the sum of the
 actual allocated component excesses from all three stages.
* Connected base-component footprint `P`: the argument of the second coordinate, as a set of
 oriented reference faces on the common lift. The period offsets remain part of `P`.
* Histories with exactly one nonempty base component of footprint `P`: the second-coordinate
 carrier `InterfaceProposedGroupHistory`, which selects one base component and requires every
 base object of the complete history to belong to it; the subtype is restricted by exact
 equality of its lifted footprint with `P`.
* Weight includes all three stages: `interfaceProposedGroupEnergy` is the allocated energy of
 its base component, as defined by `interfaceBaseFootprintComponents`.
* The third-stage carrier is unbounded in transition height. Every state has an existential
 slab witness; there is no reference-selected common finite cylinder cutoff.
* `interfacePositiveBudgetSingleComponentCoefficient_eq_of_localEncoding` consumes the exact
 coefficient-sum equality in `interfaceComponents_parent` (the single-component locality clause
 of `lem:interface-components`). The parent proves that equality by reindexing through its
 energy-preserving exact-footprint Equiv. Its hypotheses record the nonempty connected lifted
 pattern and containment in both monotone references.

### Parent-locality consumer

```lean
theorem interfacePositiveBudgetSingleComponentCoefficient_eq_of_localEncoding
 {ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hψ : IsMonotoneSurface ψ.1}
 (t: ℝ) (P: Set OrientedReferenceFace)
 (hP: P.Nonempty ∧ ∀ q r, q ∈ P → r ∈ P → PatchFaceReach P q r)
 (hφP: P ⊆ orientedReferenceFaces φ.1)
 (hψP: P ⊆ orientedReferenceFaces ψ.1):
 interfacePositiveBudgetSingleComponentCoefficient (φ := φ) (hφ := hφ) t P =
 interfacePositiveBudgetSingleComponentCoefficient (φ := ψ) (hφ := hψ) t P
```

* `t`, `P`, and `hP` are the inverse-temperature and nonempty connected-pattern inputs.
* `φ`, `ψ`, `hφ`, and `hψ` are the two same-period monotone references; `hφP` and `hψP` require
 both to contain `P`.
* The conclusion is equality of the one-component coefficients formed by summing every complete
 three-stage history with exact assigned footprint `P`.
* The proof unfolds the coefficient definition and consumes the exact same sum equality in the
 second conjunct of `interfaceComponents_parent`; that parent clause proves it by reindexing with
 its energy-preserving exact-footprint Equiv.
-/
