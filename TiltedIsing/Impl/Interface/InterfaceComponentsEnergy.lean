-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedStageEnergy

/-! # Exact retained energy and state data for interface components

The deletion and insertion bookkeeping in the proof of Lemma 3.24 [`lem:interface-components`]. These statements concern the actual component filter and the
recomputed patches; they do not assert admissibility of the recomputed
history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The recomputed third-stage patch equals a retained original defect on its
whole transverse support (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_restrictedInterface_eq_retainedDefect
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d)))
    (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support) :
    interfaceRestrictedInterface X keep c = d.val.configuration c := by
  classical
  have hd : d.val ∈ interfaceRetainedVerticalDefects X keep := by
    apply Finset.mem_filter.mpr
    refine ⟨d.property, ?_⟩
    exact ⟨d.property, hkeep⟩
  unfold interfaceRestrictedInterface
  exact rebaseAxisDefectPatch_eq_on_support _ _ _ d.val hd c hc

/-- Exact energy decomposition of the three recomputed stages into the
retained original defects (the proof of Lemma 3.24 [`lem:interface-components`]). This is the
energy identity used for independent deletion and insertion. -/
theorem interfaceComponents_restrictedEnergy_eq_retainedStageSums
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
          TiltedIsing.isingEnergy n φ.1)) +
      (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate)) +
      (∑ d ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface)) := by
  have h₁ := interfaceRestrictedIntermediate_energy X keep
  have h₂ := interfaceRestrictedOutput_energy X keep
  have h₃ := interfaceRestrictedInterface_energy X keep
  linarith

end TiltedIsing.Impl.Interface

end

/-!
## Statements

### Retained state on its support

```lean
theorem interfaceComponents_restrictedInterface_eq_retainedDefect
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d)))
    (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support) :
    interfaceRestrictedInterface X keep c = d.val.configuration c
```

* The actual complete three-stage history and its fixed reference/periods are `X` and the
  implicit parameters.
* The selected whole component condition is `hkeep` for the unique base component containing
  the third-stage defect `d`.
* Every cube over the defect's transverse support is quantified by `c` and `hc`.
* The recomputed patch agrees with the retained defect configuration on that entire support,
  exactly as the source's retained-state clause requires.
* No admissibility premise is added; this is a local state identity, not the full deletion node.

### Retained stage energy

```lean
theorem interfaceComponents_restrictedEnergy_eq_retainedStageSums
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
          TiltedIsing.isingEnergy n φ.1)) +
      (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate)) +
      (∑ d ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface))
```

* `X` supplies the actual lower history and separated third-stage family; `keep` selects whole
  connected components of their footprint-overlap graph.
* Each sum ranges over the actual retained outer, inner, or vertical states, preserving their
  original stage reference.
* The conclusion is exact additivity of the recomputed three-stage energy, proved from the
  compiled stage energy identities and telescoping.
* This statement does not claim that the recomputed configuration is an admissible complete
  history; that remains part of independent deletion.
-/
