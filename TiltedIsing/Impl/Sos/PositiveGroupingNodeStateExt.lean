-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeInsertionComponents

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Outside its support a direction-one defect equals its reference pointwise. -/
theorem sosGrouping_innerDefect_eq_reference_off_support {H : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 H) (c : Cube)
    (hc : axisPlanePoint 1 c ∉ axisSupportLift 1 d.support) : d.configuration c = H c := by
  have hf := carried_fiber_eq_of_outside_support d hc
  have hv := congrFun hf (cubeCoord c 1)
  simpa only [fiber, setCubeCoord, cubeCoord] using hv

/-- Data extensionality for actual axis defects: all remaining fields are proofs. -/
theorem sosGrouping_axisDefect_ext {i : Fin 3} {H : Cube → Bool}
    (d e : AxisTorusDefect n Θ₁ Θ₂ i H)
    (hc : d.configuration = e.configuration) (hs : d.support = e.support) : d = e := by
  cases d
  cases e
  dsimp only at hc hs
  cases hc
  cases hs
  rfl

/-- A defect is fixed by its support and its configuration on that support. Its entire
complement is already fixed by the reference; no arbitrary values are part of the code. -/
theorem sosGrouping_innerDefect_eq_of_supported_values {H : Cube → Bool}
    (d e : AxisTorusDefect n Θ₁ Θ₂ 1 H) (hs : d.support = e.support)
    (hv : ∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.support →
      d.configuration c = e.configuration c) : d = e := by
  apply sosGrouping_axisDefect_ext d e _ hs
  funext c
  by_cases hc : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support
  · exact hv c hc
  · have he : axisPlanePoint 1 c ∉ axisSupportLift 1 e.support := hs ▸ hc
    exact (sosGrouping_innerDefect_eq_reference_off_support d c hc).trans
      (sosGrouping_innerDefect_eq_reference_off_support e c he).symm

/-- Reference-typed form of the same uniqueness assertion, for comparing deletion and
insertion defects after the intermediate surfaces have been identified. -/
theorem sosGrouping_innerDefect_heq_of_supported_values {H K : Cube → Bool}
    (hHK : H = K) (d : AxisTorusDefect n Θ₁ Θ₂ 1 H)
    (e : AxisTorusDefect n Θ₁ Θ₂ 1 K) (hs : d.support = e.support)
    (hv : ∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.support →
      d.configuration c = e.configuration c) : HEq d e := by
  subst K
  exact heq_of_eq (sosGrouping_innerDefect_eq_of_supported_values d e hs hv)

/-- Finite families on equal references agree when every state in either is matched with
the same actual state in the other. -/
theorem sosGrouping_innerFamily_heq_of_stateMatches {H K : Cube → Bool}
    (hHK : H = K)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H))
    (G : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 K))
    (hFG : ∀ d ∈ F, ∃ e ∈ G, HEq d e)
    (hGF : ∀ e ∈ G, ∃ d ∈ F, HEq d e) : HEq F G := by
  subst K
  apply heq_of_eq
  ext d
  constructor
  · intro hd
    obtain ⟨e, he, hde⟩ := hFG d hd
    exact (eq_of_heq hde).symm ▸ he
  · intro hd
    obtain ⟨e, he, hed⟩ := hGF d hd
    exact eq_of_heq hed ▸ he

end TiltedIsing.Impl.Sos

end
