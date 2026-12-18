-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInitialProductionMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedWick
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import Mathlib.Tactic

/-! # Ordinary exhaustion input on the common predecessor reserve -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The ordinary production pretrim bounds follow at every visited shell
from the same one-sided remainder bounds used by the marked induction.
The output cap is finite and independent of the cutoff. -/
theorem ordinaryProductionPretrim_le_of_admissible_and_predecessor
    {D : KernelChart} (P : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η B : ℝ} {J : ℕ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hspace : κ + 12 * τ ≤ κWide)
    (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hbb : b ≤ bWide) (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hBranch : c₁ / cΓ * ((B + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1) :
    let X := P.toPrimitive
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ j ≤ J, ∀ F : Item5Cutoff, let s := infraredScale D.shell j
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F w)
        κ b s s ≤ ENNReal.ofReal (B * δ)) →
    ∀ j ≤ J, ∃ A : ENNReal, A < ⊤ ∧ ∀ F : Item5Cutoff,
      Item5OrdinaryRow.mass
        (fun r => (X.addressField j r.slot (X.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
        κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ A := by
  intro X w hOrd j hj
  have hζ := sine_inverse_le_two (X.history j).2 ((hP.2.2.2.2.2.2 j hj).2.1.trans hsmall)
  have hb₀ := zero_le_one.trans hb
  let C := D.item5OrdinaryBranchLocalConstant b M
  let U := item5SourceUnaryCost cΓ b
  let lam := c₁ / cΓ
  let W := match j with
    | 0 => (U + 2 * lam) * δ
    | _ + 1 => (U * (B + C) + 2 * lam * (B + C) ^ 2 * δ) * δ
  refine X.addressField_ordinary_pretrim_le_of_wick j hb₀ hτ hP.1 hζ
    (ENNReal.ofReal (B * δ)) (ENNReal.ofReal W) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    (hOrd j hj) ?_
  cases j with
  | zero =>
    have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
    have hlamδ : c₁ / cΓ * δ ≤ 1 := (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hδ (by linarith only [hB, hC])) (div_nonneg h₁.le hΓ.le)).trans hBranch
    exact fun F => P.ordinaryInitialWickMass_le_of_admissible hP hκ hτ hspace hrate
      hb hbb h₁.le hΓ hδ hδ₁ hlamδ hdegree F
  | succ j =>
    let tags : Set (Option ℕ) := ∅
    have hTags : P.OrdinaryEndpointBudget κWide bWide J tags 0 := by
      exact ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
    have hself : X.replaceBefore X 0 = X := by
      cases X
      simp [Item5PrimitivePrefix.replaceBefore]
    intro F
    have H := P.ordinaryMixedWickMass_le_of_admissible P hP hP tags hTags hTags hκ hτ
      hrate hb h₁ hΓ hδ hδ₁ le_rfl (zero_le_one.trans hB) hsmall hzδ hdegree 0 F j hj
    dsimp only at H
    rw [hself] at H
    apply H hBranch (hOrd (j + 1) hj F) _ false
    simp [tags, Item5AddressFamily.allSegmentsWeight, Item5AddressFamily.cutoffMass,
      Item5OrdinaryRow.mass]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
