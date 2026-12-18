-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
import Mathlib.Tactic

/-! # Scale reserve for the cutoff-zero correction sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Reduce the ordinary budget and outer scale before choosing the
member. The resulting reserve pays a marked pointwise correction line
as well as the integrated line. Twice the new budget is admissible as
the strict ordinary threshold in the section summability estimate. -/
theorem physicalT3_nativeUV_correctionScaleCaps_of_memberScaleCaps
    (ε : ConditionalRGDegreeParameter) {cap ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hcap : 0 < cap) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hcaps : ∀ s b : ℝ, 0 < s → s ≤ cap → b ≤ 1 →
      VacuumPlanarMemberScaleCaps ε s b ρ δ Ci Cg Ci' Cg' Cp') :
    ∃ cap' budget : ℝ,
      0 < cap' ∧ cap' ≤ cap ∧ 0 < budget ∧ budget ≤ δ ∧
      (∀ s b : ℝ, 0 < s → s ≤ cap' → b ≤ 1 →
        VacuumPlanarMemberScaleCaps ε s b ρ budget Ci Cg Ci' Cg' Cp') ∧
      2 * max (Cp / Cg) (Ci / Cg) * (2 * budget) < 1 := by
  let K := max 1 (max (Cp / Cg) (Ci / Cg))
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  let budget := min δ (1 / (8 * K))
  have hBudget : 0 < budget := lt_min hδ (by positivity)
  let J := 6 * ρ^2 + ρ^4
  have hJ : 0 < J := by unfold J; positivity
  let cap' := min cap (budget / (2 * J))
  refine ⟨cap', budget, lt_min hcap (by positivity), min_le_left _ _, hBudget,
    min_le_left _ _, ?_, ?_⟩
  · intro s b hs hsize hb
    obtain ⟨hParam,hScale,hDegree,_,hInverse,hAct⟩ :=
      hcaps s b hs (hsize.trans (min_le_left _ _)) hb
    have hComp := (le_div_iff₀ (show 0 < 2 * J by positivity)).mp
      (hsize.trans (min_le_right _ _))
    obtain ⟨hGram,hUnary,hBranch,hRatio,hSmall⟩ := hAct
    exact ⟨hParam,hScale,hDegree,by change J * s ≤ budget / 2; linarith,hInverse,
      hGram,hUnary,hBranch,hRatio,fun x hx hxBudget => hSmall x hx (hxBudget.trans (min_le_left _ _))⟩
  · have h := (le_div_iff₀ (show 0 < 8 * K by positivity)).mp
      (min_le_right δ (1 / (8 * K)))
    calc
      2 * max (Cp / Cg) (Ci / Cg) * (2 * budget) ≤ 2 * K * (2 * budget) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity)
      _ < 1 := by linarith

end TiltedIsing.Impl.RG.Packet3
