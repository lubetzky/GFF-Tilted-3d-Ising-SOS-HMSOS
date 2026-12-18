-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedEndpointFlow
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import Mathlib.Tactic

/-! # Narrowing the wide item 5 input reserve -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem ordinaryEndpoint_le_of_weights {D : KernelChart} (V : JetKernel D.p)
    {κ κWide b bWide : ℝ} (hκ : κ ≤ κWide) (hb : 0 ≤ b) (hbb : b ≤ bWide) :
    wickJoinedNormAt V κ b (infraredScale D.shell 0) ≤
      wickJoinedNormAt V κWide bWide (infraredScale D.shell 0) := by
  have hs : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
  exact (joinedEndpoint_le_of_degree V hb hbb hs).trans
    (wickJoinedNormAt_mono_rate V hκ bWide _ hs.le)

private theorem endpointMass_le_of_weights (U : SourceWord → Raw)
    {κ κWide b bWide s ρ : ℝ} (hκ : κ ≤ κWide) (hb : 0 ≤ b) (hbb : b ≤ bWide)
    (hs : 0 < s) : item5EndpointMass U κ b s ρ ≤ item5EndpointMass U κWide bWide s ρ := by
  unfold item5EndpointMass
  exact ENNReal.tsum_le_tsum fun m => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun n => item5JointSectorMass_mono U hκ hb hbb hs n m) _

variable {D : KernelChart} {P Q : Item5PrescribedExpansion D}

/-- A single larger input reserve may serve both the finite comparison
and the qualitative exhaustion proof. Admissibility descends to the
weights used by either argument. -/
theorem admissible_of_le_weights
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 ≤ b) (hbb : b ≤ bWide)
    (h : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J) :
    P.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J := by
  refine ⟨h.1, (ordinaryEndpoint_le_of_weights P.ordinary hκWide hb hbb).trans h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, ?_⟩
  · exact (endpointMass_le_of_weights _ hκWide hb hbb
      (div_pos D.shell.dStar.property (by positivity))).trans h.2.2.2.2.2.1
  · intro j hj
    obtain ⟨hLoc, hIn, hOut, hSource, hPair⟩ := h.2.2.2.2.2.2 j hj
    refine ⟨hLoc, hIn, hOut, hSource, ?_⟩
    cases j with
    | zero => exact KernelChart.item5ShellControl_initial_lowerRate hκ hκWide hPair
    | succ j => exact D.item5ShellControl_positive_lowerRate j hκ hκWide hPair

/-- The chronological endpoint and covariance difference budgets descend
to smaller spatial and degree weights with the original activities. -/
theorem differenceBudget_of_le_weights
    {κ κWide b bWide ρ c₁ cΓ M η aIn : ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hκWide : κ ≤ κWide) (hb : 0 ≤ b) (hbb : b ≤ bWide)
    (h : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J) :
    P.DifferenceBudget Q κ b ρ c₁ cΓ M η aIn a J := by
  refine ⟨h.1, (ordinaryEndpoint_le_of_weights _ hκWide hb hbb).trans h.2.1, ?_, ?_⟩
  · exact (endpointMass_le_of_weights _ hκWide hb hbb
      (div_pos D.shell.dStar.property (by positivity))).trans h.2.2.1
  · intro j hj
    obtain ⟨ha, hLocal, hSource, hPair⟩ := h.2.2.2 j hj
    refine ⟨ha, hLocal, hSource, ?_⟩
    intro α β haxes
    obtain ⟨hLine, hEntry⟩ := hPair α β haxes
    refine ⟨?_, hEntry⟩
    intro l r
    let s := infraredScale D.shell j
    let V (x : Pt) := ‖sineWickCovariance (Q.oldPair j).value α β (l, x) (r, 0) -
      sineWickCovariance (P.oldPair j).value α β (l, x) (r, 0)‖
    let F (κ : ℝ) (x : Pt) := V x * jetKernelOneStepLineWeight κ s x
    have hm x : F κ x ≤ F κWide x := by
      unfold F jetKernelOneStepLineWeight
      gcongr
    obtain ⟨hSum, hBound⟩ := hLine l r
    have hs : Summable (F κ) := by
      exact hSum.of_nonneg_of_le (fun x => by unfold F jetKernelOneStepLineWeight; positivity) hm
    exact ⟨hs, (hs.tsum_le_tsum hm hSum).trans hBound⟩

/-- A selected ordinary endpoint remains bounded at narrower input weights. -/
theorem ordinaryEndpointBudget_of_le_weights
    {κ κWide b bWide q : ℝ} {J : ℕ} {tags : Set (Option ℕ)}
    (hκWide : κ ≤ κWide) (hb : 0 ≤ b) (hbb : b ≤ bWide)
    (h : P.OrdinaryEndpointBudget κWide bWide J tags q) :
    P.OrdinaryEndpointBudget κ b J tags q :=
  ⟨fun ht => (ordinaryEndpoint_le_of_weights P.ordinary hκWide hb hbb).trans (h.1 ht), h.2⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
