-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceEndpoints
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointOrigin

import Mathlib.Tactic

/-! # First-source pin for the joined endpoint mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The joined endpoint price for the retained source orders is the sum
of the singleton and pair masses at one pin. Every fermion degree and
every retained source position still carries the original Item 5 weight. -/
theorem routeBSourceEndpoint_mass_eq_first_two_origin_of_translation
    {D : KernelChart} {U : PosWord → Raw} (hU : SourceTranslation D.p U)
    (ell : ℂ) (κ : ℝ) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (ρ : ℝ) :
    item5EndpointMass (Item5Expansion.positiveWords (routeBSourceEndpoint ell U)) κ b s ρ =
      ∑ m ∈ Finset.range 2, ENNReal.ofReal (ρ ^ (m + 1)) *
        ∑' i : SourceJointIndex m 0,
          ENNReal.ofReal ‖sourceJointCoefficient κ b s
            (Item5Expansion.positiveWords (routeBSourceEndpoint ell U)) i‖ := by
  have hTrans : SourceTranslation D.p (routeBSourceEndpoint ell U) := by
    intro m e f t h n a x
    simp only [routeBSourceEndpoint, List.length_ofFn]
    split
    · rw [hU m e f t h, mul_assoc]
    · rw [zero_mul]
  rw [sourceEndpointMass_eq_origin_of_translation hTrans κ hb hs ρ]
  refine tsum_eq_sum fun m hm => ?_
  have hlen : ¬ m ≤ 1 := by
    simp only [Finset.mem_range] at hm
    omega
  have hzero (i : SourceJointIndex m 0) :
      sourceJointCoefficient κ b s
        (Item5Expansion.positiveWords (routeBSourceEndpoint ell U)) i = 0 := by
    unfold sourceJointCoefficient
    rw [List.ofFn_succ]
    simp [Item5Expansion.positiveWords, routeBSourceEndpoint, hlen]
  simp [hzero]

end TiltedIsing.Impl.RG.Packet3
