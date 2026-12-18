-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.WitnessTail
import TiltedIsing.Impl.V2.CoefficientRgCoreSpine0ApprovedInputs
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass

@[expose] public section

open Filter
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.V2

/-- The marked witness tails follow from the GMT17 input. -/
theorem witnessPackageV2_1_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    WitnessPackageV2_1 := by
  intro F hF W m
  let G : Family := { F with marks := some m }
  have hw : WitnessTail F m :=
    (coefficientRgCoreV2_of_GMT17Proposition10Input h12 G hF).2 m rfl
  obtain ⟨C, c, hC, hc, he⟩ := hw
  obtain ⟨K, r, hK, hr, hd⟩ :=
    packet6_canonicalWitnessEventMassTail_of_GMT17Proposition10Input F hF m W h12
  obtain ⟨b, hb⟩ := eventually_atTop.mp (he.and hd)
  refine ⟨max C K, min c r, max 1 b, hC.trans_le (le_max_left ..), lt_min hc hr,
    one_pos.trans_le (le_max_left ..), ?_⟩
  intro β hβ hactive
  obtain ⟨h₁, h₂⟩ := hb β ((le_max_right ..).trans hβ)
  obtain ⟨N, hn⟩ := h₁ hactive
  obtain ⟨J, hj⟩ := h₂ hactive
  have weaken {A u : ℝ} (hA : A ≤ max C K) (hu : min c r ≤ u) (s : ℕ) :
      A * Real.exp (-u * max (s : ℝ) ((F.D.slice β).fatSize β)) ≤
      max C K * Real.exp (-min c r * max (s : ℝ) ((F.D.slice β).fatSize β)) :=
    mul_le_mul hA (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hu)
        (le_max_of_le_left (Nat.cast_nonneg s)))) (Real.exp_pos _).le
      (hC.le.trans (le_max_left ..))
  refine ⟨max N J, ?_, ?_⟩
  · intro T hT ht ξ hx w hw
    obtain ⟨hne, hmass⟩ := hj T hT ((le_max_right ..).trans ht) ξ hx w hw
    refine ⟨hne, ?_⟩
    intro x s hs
    exact (le_of_eventMass_le_of_event_eq le_rfl rfl (hmass x s hs)).trans
      (weaken (le_max_right ..) (min_le_right ..) s)
  · intro n a b ht hx hT
    obtain ⟨hk, hmass⟩ := hn n a b ((le_max_left ..).trans ht) hx hT
    refine ⟨hk, ?_⟩
    intro x s hs
    exact (le_of_eventMass_le_of_event_eq le_rfl rfl (hmass x s hs)).trans
      (weaken (le_max_left ..) (min_le_left ..) s)

end TiltedIsing.V2

end
