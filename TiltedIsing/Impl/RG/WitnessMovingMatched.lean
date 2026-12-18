-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesCount
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalSelection
public import TiltedIsing.Impl.RG.CoefficientRgMatchedFlowUniform
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedRate
import Mathlib.Tactic

/-! # The matching hypothesis of the producer route and its realized members

`Packet6MatchedMembersOnSlopes F K S activity` is the internal matching hypothesis: for the selected first step `S` and the
activity `activity` fixed before the cap, a parameter record `MP` tied to `S` and, for every large
`beta`, slope `xi: F.K` and weight `w: K`, a matched flow member with the explicit moving family
`(S.constants, S.familyAt w ...)`. It is a DEFINITION of a proposition, not a theorem: nothing in the
repository proves it for a general `F.D` (the variant
`Packet6MatchedMembersOnSlopesC3` is proved in `WitnessMovingC3MatchedUniform.lean`).

`packet6_realizedMembers_of_matchedMembers` turns it, at a prescribed trim rate, into the realized
sampled members of the diagonal seed: the exponent `cd` is lowered to `min cd (trimRate/2)` by
`isMatchedFlowMember_withMovingExponent` (the explicit tie is kept), and
`lastMode_realizedSampledMemberAt_of_I103Tie` extracts the member. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer

noncomputable section

/-- The matching hypothesis, with the selected first step
`S` and the activity as parameters. -/
def Packet6MatchedMembersOnSlopes [LinearOrder FieldOccurrence]
    (F : Family) (K : Set NormalizedLiquidWeight) {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep K cap extExponent extBound)
    (activity : {x : ℝ // 0 < x}) : Prop :=
  ∃ (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val),
    MP.c = activity ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ (ξ : F.K) (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
        ∃ (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
          O.IsMatchedFlowMemberWith MP S.constants
            (S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm)
            (F.D.slice β) β hβ ξ.val hξ w.val.toLiquidHoneycombWeights

set_option backward.isDefEq.respectTransparency false in
/-- Realized sampled members from the matching hypothesis, at a lowered exponent `cd < trimRate`. -/
theorem packet6_realizedMembers_of_matchedMembers [LinearOrder FieldOccurrence]
    (F : Family) (K : Set NormalizedLiquidWeight) {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep K cap extExponent extBound)
    (activity : {x : ℝ // 0 < x}) (hMatch : Packet6MatchedMembersOnSlopes F K S activity)
    (trimRate : ℝ) (hTrim : 0 < trimRate) :
    ∃ MP : CoefficientRgMatchedFlowParameters,
      MP.s₀ = S.s ∧ MP.bStar = S.b.val ∧ MP.c = activity ∧ MP.cd < trimRate ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
        ∀ (ξ : F.K) (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
          ∃ M : LastModeSampledNormalizationMember (S.exactZero w),
            LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M := by
  obtain ⟨MP, hs, hb, hc, hev⟩ := hMatch
  have hcd : 0 < min MP.cd (trimRate / 2) := lt_min MP.cd_pos (half_pos hTrim)
  let MP' : CoefficientRgMatchedFlowParameters := { MP with cd := min MP.cd (trimRate / 2), cd_pos := hcd }
  refine ⟨MP', hs, hb, hc, ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (half_lt_self hTrim)
  filter_upwards [hev] with β hβev
  intro hβ ξ hξ w
  obtain ⟨D, O, hwith⟩ := hβev hβ ξ hξ w
  have hmem : O.toSampled.IsMatchedFlowMember MP (F.D.slice β) β hβ ξ.val hξ
      w.val.toLiquidHoneycombWeights :=
    (CoefficientRgMatchedBulkFlowOutput.isMatchedFlowMember_toSampled_iff MP O _ β hβ ξ.val hξ _).mpr
      ((O.isMatchedFlowMember_iff_exists_with _ β hβ ξ.val hξ _).mpr
        ⟨S.constants, S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm, hwith⟩)
  have hmem' := CoefficientRgSampledMatchedBulkFlowOutput.isMatchedFlowMember_withMovingExponent MP
    O.toSampled hmem (min MP.cd (trimRate / 2)) hcd (min_le_left _ _)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htie⟩ := hwith
  obtain ⟨M, hM, -⟩ := lastMode_realizedSampledMemberAt_of_I103Tie
    (D := D) (F := F.D.slice β) (β := β) (hβ := hβ) (ξ := ξ.val) (hξ := hξ)
    w.val.toLiquidHoneycombWeights MP' (S.exactZero w) (S.chart_eq w)
    (hs.trans (S.s_eq w).symm) (hb.trans (S.b_eq w).symm)
    (S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm) (S.family w)
    (S.familyAt_heq w MP.s₀ MP.bStar hs.symm hb.symm) S.sites
    (O.toSampled.withMovingExponent (min MP.cd (trimRate / 2)) hcd
      ((min_le_left _ _).trans_eq hmem.2.2.2.1.symm)
      (hmem.1.symm ▸ ((F.D.slice β).beta_positive β hβ).le))
    hmem' htie
  exact ⟨M, by simpa only [S.s_eq w] using hM⟩

end

end TiltedIsing.Impl.RG.Weak51

