-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceSummed

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import Mathlib.Tactic

/-! # Ordinary covariance births from the prescribed difference budget -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The positive-shell covariance contribution to the ordinary branching
mass costs one primitive difference activity. The common cutoff and the
required endpoint factor are carried by the actual one-sided predecessor. -/
theorem ordinaryWickMarkMass_branch_le_child_add_covariance_of_admissible
    {D : KernelChart} {b cΓ B M : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs c₁ δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → 0 ≤ c₁ →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
      let s := infraredScale D.shell (j + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ tag : Bool, Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s ≤
        ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, old.ordinaryWickMarkMass new F (j + 1) false κ b τ (keep tag) ≤
        (∑' r, P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (keep tag)) +
          ENNReal.ofReal (C * (if tag then q else 1) * a (j + 1)) := by
  obtain ⟨C₀, hC₀, hcount⟩ :=
    ordinaryWickMarkMass_branch_le_child_add_covariance_of_predecessor (D := D) hb hΓ hB hM hdegree
  refine ⟨C₀ * (193 / 96), by positivity, ?_⟩
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs c₁ δ q η aIn a
    hκ hτ hrate hc₁ hδ hδ₁ hq hsmall hzδ x hx hsmallBranch hP hQ hPQ hTags old new s keep hPred tag
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  have hrate₀ : 0 ≤ rate := by unfold rate; positivity
  obtain ⟨hsP, hsQ, hrel, _, _, ha, hratio, hprice⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hPQ hsmall hj
  obtain ⟨_, hzP, _, _, _⟩ := hP.2.2.2.2.2.2 (j + 1) hj
  obtain ⟨hcQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 (j + 1) hj
  have hPlo := (ratio_norm_bounds (hzP.trans hsmall)).1
  have hQlo := (ratio_norm_bounds (hzQ.trans hsmall)).1
  have hTag (h : some (j + 1) ∈ tags) :
      ‖(Q.history (j + 1)).1‖ ≤ q ∧ ‖(Q.history (j + 1)).2‖ ≤ q := by
    have hbnd := hTags.2 (j + 1) hj h
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hbnd,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hbnd⟩
  have hs := hcount P Q j F tags tag hκ hτ hc₁ ha hδ hδ₁ hq hx hsmallBranch
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsP)
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsQ) (hrel.lowerRate hrate)
    ((le_max_left ..).trans hratio) hPlo ((le_max_right ..).trans hratio) hQlo
    hcQ (hzQ.trans hzδ) hTag hprice hPred
  refine hs.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hact : (if tag then q else δ) ≤ (if tag then q else 1) := by cases tag <;> simp [hδ₁]
  calc
    C₀ * (if tag then q else δ) * ((193 / 96) * a (j + 1)) ≤
        C₀ * (if tag then q else 1) * ((193 / 96) * a (j + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hact hC₀) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
