-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsEnergy
public import TiltedIsing.Impl.Sos.CarriedComponentsLemma

/-! # SOS lower-stage bridge for interface components

The lower two stages of an interface history are an actual `twoStepHistory`.
Selecting a whole base interface component therefore selects whole connected
components of its lower SOS history.  This module identifies the retained
families and recomputed lower surfaces with the unconditional SOS deletion
theorem (the proof of Lemma 3.24 [`lem:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The lower SOS component selected by retaining its containing base-interface
component (the proof of Lemma 3.24 [`lem:interface-components`]). -/
def interfaceComponents_keepLower
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (C : (historyOverlapGraph X.lower).ConnectedComponent) : Prop :=
  keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inl C))

/-- Outer defects retained by a base-interface selection are exactly the outer
defects selected by the induced SOS component predicate. -/
theorem interfaceComponents_retainedOuter_eq_sosSelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    interfaceRetainedOuterDefects X.lower X.verticalDefects keep =
      sosSelectedOuterSubfamily X.lower (interfaceComponents_keepLower X keep) := by
  classical
  ext a
  exact Iff.rfl

/-- Inner defects retained by a base-interface selection are exactly the inner
defects selected by the induced SOS component predicate. -/
theorem interfaceComponents_retainedInner_eq_sosSelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    interfaceRetainedInnerDefects X.lower X.verticalDefects keep =
      sosSelectedInnerSubfamily X.lower (interfaceComponents_keepLower X keep) := by
  classical
  ext g
  exact Iff.rfl

/-- The first recomputed interface stage is the SOS selection stage. -/
theorem interfaceComponents_restrictedIntermediate_eq_sosSelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    interfaceRestrictedIntermediate X.lower X.verticalDefects keep =
      sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep) := by
  change combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
      (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
      (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) =
    combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
      (sosSelectedOuterSubfamily X.lower (interfaceComponents_keepLower X keep))
      (sosSelectedOuterSubfamily_separated X.lower
        (interfaceComponents_keepLower X keep))
  cases interfaceComponents_retainedOuter_eq_sosSelected X keep
  rfl

/-- The second recomputed interface stage is the SOS selected final surface. -/
theorem interfaceComponents_restrictedOutput_eq_sosSelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    interfaceRestrictedOutput X.lower X.verticalDefects keep =
      sosSelectedFinal X.lower (interfaceComponents_keepLower X keep) := by
  change rebaseAxisDefectPatch
      (interfaceRetainedInnerDefects X.lower X.verticalDefects keep)
      (interfaceRetainedInnerDefects_separated X.lower X.verticalDefects keep)
      (interfaceRestrictedIntermediate X.lower X.verticalDefects keep) =
    rebaseAxisDefectPatch
      (sosSelectedInnerSubfamily X.lower (interfaceComponents_keepLower X keep))
      (sosSelectedInnerSubfamily_separated X.lower
        (interfaceComponents_keepLower X keep))
      (sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep))
  cases interfaceComponents_retainedInner_eq_sosSelected X keep
  cases interfaceComponents_restrictedIntermediate_eq_sosSelected X keep
  rfl

/-- Deleting whole base-interface groups gives the SOS-admissible recomputed
lower two-stage history, with its outer and inner retained families identified
and its two resulting surfaces equal to the interface recomputations.  The
third-stage interface state is deliberately left for the first-fiber bridge
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_lowerDeletion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
      h'.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      h'.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      HEq h'.innerDefects
        (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep)) ∧
      h'.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      (∀ g : SosSelectedInnerIndex X.lower (interfaceComponents_keepLower X keep),
        (TiltedIsing.isingEnergy n
            (sosSelectedInnerRebaseIndex X.lower (interfaceComponents_keepLower X keep) g).configuration : ℤ) -
            TiltedIsing.isingEnergy n
              (sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep)) =
          (TiltedIsing.isingEnergy n g.1.val.configuration : ℤ) -
            TiltedIsing.isingEnergy n X.lower.intermediate) ∧
      twoStepHistory.excess h' =
        (∑ d ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        ∑ d ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate) := by
  obtain ⟨h', houter, hintermediate, hinner, hfinal, hexcesses, hexcess⟩ :=
    sosCarriedDeletion X.lower (interfaceComponents_keepLower X keep)
  refine ⟨h', ?_, ?_, hinner, ?_, hexcesses, ?_⟩
  · rw [houter, interfaceComponents_retainedOuter_eq_sosSelected]
  · rw [hintermediate, interfaceComponents_restrictedIntermediate_eq_sosSelected]
  · rw [hfinal, interfaceComponents_restrictedOutput_eq_sosSelected]
  · rw [hexcess, interfaceComponents_retainedOuter_eq_sosSelected,
      interfaceComponents_retainedInner_eq_sosSelected]

end TiltedIsing.Impl.Interface

end

/-!
## Lower-stage deletion bridge

```lean
theorem interfaceComponents_lowerDeletion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
      h'.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      h'.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      HEq h'.innerDefects
        (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep)) ∧
      h'.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      (∀ g : SosSelectedInnerIndex X.lower (interfaceComponents_keepLower X keep),
        (TiltedIsing.isingEnergy n
            (sosSelectedInnerRebaseIndex X.lower (interfaceComponents_keepLower X keep) g).configuration : ℤ) -
            TiltedIsing.isingEnergy n
              (sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep)) =
          (TiltedIsing.isingEnergy n g.1.val.configuration : ℤ) -
            TiltedIsing.isingEnergy n X.lower.intermediate) ∧
      twoStepHistory.excess h' =
        (∑ d ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        ∑ d ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate)
```

* Actual complete interface history and selected whole base groups: `X` and `keep`.
* Outer defects: the first equality identifies the recomputed history's outer family with the
  actual retained outer family.
* Intermediate state: the second equality identifies the lower first-stage recomputation.
* Inner states: the `HEq` records the SOS theorem's transported inner defects over the new
  intermediate; the fifth clause preserves each retained inner excess.
* Final lower state: the fourth equality identifies its final surface with the interface's
  recomputed output.
* Exact retained lower excess: the final equality is the sum of actual retained outer and inner
  energy increments.
* Source scope: this proves the first two stages of the proof of Lemma 3.24 [`lem:interface-components`] using
  `sosCarriedDeletion`; admissibility of the recomputed third-stage interface remains a separate
  obligation of `lem:interface-components#independent-deletion`.
-/
