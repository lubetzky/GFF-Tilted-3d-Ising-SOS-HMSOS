-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBEndpointRate
public import TiltedIsing.Impl.RG.RouteBReferenceCompactEndpointScaledRate

/-! # The canonical endpoint rate satisfies the sampling reserve -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The canonical rate shares one exponent with the five UV bounds and
fits the sampling reserve uniformly over selected scales. -/
theorem packet8RouteBEndpointRate_sampling (sp : P188.Pos) :
    ∃ η : ℝ, 0 < η ∧
      2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 one_pos).choose ∧
      2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose ∧
      2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose ∧
      2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose ∧
      2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose ∧
      24*(packet8RouteBEndpointRate sp).val ≤
        min jetCircularSampling_row_bound.choose_spec.choose
          (η / Real.sqrt (max 1 (4*sp.val))) := by
  let a := nativeUVC3TorusShellEdgeMass_le 1 one_pos
  let b := nativeUVC3TopShellEdgeMass_le false
  let c := nativeUVC3TopShellEdgeMass_le true
  let d := nativeUVC3TopBubbleDifference_weightedMoment_le false
  let e := nativeUVC3TopBubbleDifference_weightedMoment_le true
  let η := min a.choose (min (min b.choose c.choose) (min d.choose e.choose)) / 2
  have hη : 0 < η := half_pos (lt_min a.choose_spec.choose_spec.1
    (lt_min (lt_min b.choose_spec.choose_spec.1 c.choose_spec.choose_spec.1)
      (lt_min d.choose_spec.choose_spec.1 e.choose_spec.choose_spec.1)))
  refine ⟨η, hη, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [η]; linarith [min_le_left a.choose (min (min b.choose c.choose) (min d.choose e.choose))]
  · dsimp [η]; linarith [min_le_right a.choose (min (min b.choose c.choose) (min d.choose e.choose)), min_le_left (min b.choose c.choose) (min d.choose e.choose), min_le_left b.choose c.choose]
  · dsimp [η]; linarith [min_le_right a.choose (min (min b.choose c.choose) (min d.choose e.choose)), min_le_left (min b.choose c.choose) (min d.choose e.choose), min_le_right b.choose c.choose]
  · dsimp [η]; linarith [min_le_right a.choose (min (min b.choose c.choose) (min d.choose e.choose)), min_le_right (min b.choose c.choose) (min d.choose e.choose), min_le_left d.choose e.choose]
  · dsimp [η]; linarith [min_le_right a.choose (min (min b.choose c.choose) (min d.choose e.choose)), min_le_right (min b.choose c.choose) (min d.choose e.choose), min_le_right d.choose e.choose]
  · dsimp [packet8RouteBEndpointRate]
    dsimp [η, a, b, c, d, e]
    have hx (x : ℝ) : 24 * (x / 24) = x := by ring
    rw [hx]
    exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))

end TiltedIsing.Impl.RG.Weak51
