-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprint
public import TiltedIsing.Impl.Interface.InterfaceFootprintsConnected

/-! # Connected core of an expanded footprint

The expanded footprint contains the old base-component footprint, and
the latter is connected in the physical quotient. This is the already
available connected core used by the full connectivity argument in the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; it does not claim that the added
projected changes are connected to that core.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The old base footprint is a connected subpattern of the expanded
footprint on the physical quotient, using the definitions at §3.3.6 [`sec:interface-perturbed-projected-history`] and the component connectivity argument in the proof of Lemma 3.24 [`lem:interface-components`]. -/
theorem interfaceExpandedFootprint_connectedCore
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' P)).Connected ∧
      quotientOrientedFace Q '' P ⊆
        quotientOrientedFace Q '' interfaceExpandedFootprint X C := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
  refine ⟨?_, ?_⟩
  · exact interfaceBaseFootprint_quotientConnected X C
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact ⟨r, interfaceExpandedFootprint_old_subset X C hr, rfl⟩

end TiltedIsing.Impl.Interface

/-!
## `interfaceExpandedFootprint_connectedCore`

```lean
theorem interfaceExpandedFootprint_connectedCore
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' P)).Connected ∧
      quotientOrientedFace Q '' P ⊆
        quotientOrientedFace Q '' interfaceExpandedFootprint X C
```

* Complete history and base component: `X` and `C` are the actual source carriers.
* Physical quotient: `Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂`.
* Old component footprint: `P` is the first coordinate of `interfaceBaseFootprintComponents`.
* Connectedness of the old footprint: the first conjunct uses the `interfaceBaseFootprint_quotientConnected` theorem.
* Inclusion into the expanded footprint: the second conjunct uses
  `interfaceExpandedFootprint_old_subset` and passes to quotient images.
* The added projected changes and their attachment to `P` are not asserted here.
-/
