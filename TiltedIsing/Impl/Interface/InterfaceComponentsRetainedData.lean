-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsEnergy

/-! # Retained states and exact excess under component restriction

This packages the state and energy clauses used in the independent-deletion
and independent-insertion arguments of the proof of Lemma 3.24 [`lem:interface-components`].
It does not assert admissibility of a recomputed history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Restricting to selected whole base components preserves every retained
third-stage state on its support, the complete lower reference data in its
two-square neighborhood, and the exact sum of retained stage excesses
(the proof of Lemma 3.24 [`lem:interface-components`]). Admissibility is not part of this
geometric and energy identity. -/
theorem interfaceComponents_restrictionRetainedData
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d))) :
    (∀ c : Cube, axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support →
      interfaceRestrictedInterface X keep c = X.interface c) ∧
    axisReferenceFootprint 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
        (nbhd2 (axisSupportLift 2 d.val.support)) =
      axisReferenceFootprint 2 X.lower.finalSurface
        (nbhd2 (axisSupportLift 2 d.val.support)) ∧
    ((TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      ∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1) +
      ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate) +
      ∑ e ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n e.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hrestricted := interfaceComponents_restrictedInterface_eq_retainedDefect
      X keep d hkeep c hc
    have horiginal : X.interface c = d.val.configuration c := by
      rw [X.interfaceIsPatch]
      exact combineAxisDefectFamily_eq_on_support X.verticalDefects X.verticalSeparated
        d.val d.property c hc
    exact hrestricted.trans horiginal.symm
  · exact interfaceRestrictedLower_referenceFootprint_eq X.lower X.verticalDefects keep d hkeep
  · simpa [add_assoc] using
      interfaceComponents_restrictedEnergy_eq_retainedStageSums X keep

/-- The energy of the simultaneous patch of selected whole base groups is
the sum of their original stage-local excesses (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_restrictionAdditiveExcess
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      ∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1) +
      ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate) +
      ∑ d ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface) := by
  simpa [add_assoc] using
    interfaceComponents_restrictedEnergy_eq_retainedStageSums X keep

end TiltedIsing.Impl.Interface

end

/-!
## Retained data under whole-component restriction

```lean
theorem interfaceComponents_restrictionRetainedData
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d))) :
    (∀ c : Cube, axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support →
      interfaceRestrictedInterface X keep c = X.interface c) ∧
    axisReferenceFootprint 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
        (nbhd2 (axisSupportLift 2 d.val.support)) =
      axisReferenceFootprint 2 X.lower.finalSurface
        (nbhd2 (axisSupportLift 2 d.val.support)) ∧
    ((TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      ∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1) +
      ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate) +
      ∑ e ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n e.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface))
```

* Fixed reference, periods, and actual admissible three-stage history: `φ hφ X`.
* Selected whole base groups: `keep`; no stage-wise selection is introduced.
* Retained third-stage defect: `d`, with its selected-group condition `hkeep`.
* Retained state on its support: the first conjunct, for every cube over `d`'s direction-2 support.
* Reference dots and walls in the full two-square neighborhood: the second conjunct.
* Exact retained excess: the final conjunct, as the sum of the actual outer, inner, and vertical defect energy differences.
* This helper proves the state and energy clauses in the proof of Lemma 3.24 [`lem:interface-components`]; it does not assert that the restricted configurations form an admissible history.

### Additive energy of simultaneous insertion

```lean
theorem interfaceComponents_restrictionAdditiveExcess
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      ∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1) +
      ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate) +
      ∑ d ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface)
```

* `X` is the actual source history; `keep` selects whole components in its base overlap graph.
* The three sums retain the original reference for each stage.
* This is the additive-energy clause of the proof of Lemma 3.24 [`lem:interface-components`]; admissibility of the recombined history remains separate.

-/
