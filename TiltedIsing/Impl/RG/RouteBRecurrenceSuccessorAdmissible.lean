-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSplit
public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformScales

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourcePairedShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # Successor channels at the admissible Item 5 prices -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The carry split applies at every tail depth once the admissible
kinetic term fits the common activity threshold. -/
theorem packet9RouteB_successor_le_carry_old_fresh_of_admissible
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (J l : ℕ) (hJ : 0 < J)
    {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ κ b τ ell : ℝ}
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 (J + l))
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 (J + l))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192)
    (hsmall : Cz * δ ^ 2 ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ell)))) :
    ∀ t, packet9RouteBTailIncomingMass Y P A F κ b τ (J + (l + 1)) t ≤
      ENNReal.ofReal (decay (3 / 4)) * packet9RouteBTailIncomingMass Y P A F κ b τ (J + l) t +
        (packet9RouteBSuccessorOldMass Y P A F κ b τ (J + l) t +
          packet9RouteBSuccessorFreshMass Y P A F κ b τ (J + l) t) := by
  let j := J + l - 1
  have hj : j + 1 = J + l := by dsimp [j]; omega
  have hY' : ‖(Y.toPrimitive.history (j + 1)).2‖ ≤ Cz * δ ^ 2 := by
    change ‖(Y.history (j + 1)).2‖ ≤ Cz * δ ^ 2
    rw [hj]
    exact (hY.2.2.2.2.2.2 (J + l) le_rfl).2.1
  have hP' : ‖(P.toPrimitive.history (j + 1)).2‖ ≤ Cz * δ ^ 2 := by
    change ‖(P.history (j + 1)).2‖ ≤ Cz * δ ^ 2
    rw [hj]
    exact (hP.2.2.2.2.2.2 (J + l) le_rfl).2.1
  have hKin (V : Item5PrimitivePrefix G)
      (hV : V ∈ ({P.toPrimitive, Y.toPrimitive} : Set (Item5PrimitivePrefix G))) :
      ‖(V.history (j + 1)).2‖ ≤ Cz * δ ^ 2 := by
    rcases Set.mem_insert_iff.mp hV with h | h
    · subst V
      exact hP'
    · rw [Set.mem_singleton_iff.mp h]
      exact hY'
  have hDiv (V : Item5PrimitivePrefix G)
      (hV : V ∈ ({P.toPrimitive, Y.toPrimitive} : Set (Item5PrimitivePrefix G))) :
      1 + (V.history (j + 1)).2 ≠ 0 ∧ ‖(1 + (V.history (j + 1)).2)⁻¹‖ ≤ 4 / 3 := by
    have hz := (hKin V hV).trans (hsmall.trans (min_le_left _ _))
    refine ⟨norm_pos_iff.mp ((by norm_num : 0 < (95 / 96 : ℝ)).trans_le
      (Item5PrescribedExpansion.ratio_norm_bounds hz).1), ?_⟩
    exact (jetCarry_inverse_norm_le _ (by simpa only [add_sub_cancel_left] using hz)).trans
      (by norm_num)
  have H := packet9RouteB_successor_le_carry_old_fresh Y P hY.2.2.1 hP.2.2.1 A F j
    (τ := τ) hκ hb hell hell' (fun V hV => (hKin V hV).trans (hsmall.trans (min_le_right _ _))) hDiv
  have hs : j + 2 = J + (l + 1) := by omega
  rw [hs, hj] at H
  exact H

/-- At a visited shell the admissible old-unit pairing supplies the
tree control at the tested rate and the paired control at twice its
line and Gram prices. The same kinetic bound supplies the degree reserve. -/
theorem packet9RouteB_successorShell_of_admissible
    {G : KernelChart} (P : Item5PrescribedExpansion G) (j : ℕ)
    {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ κ b : ℝ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) :
    let ζ := 1 + (P.history j).2
    (∀ e v w, ‖P.source j e v w‖ ≤ Cs) ∧
    (95 / 96 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 97 / 96 ∧ ζ ≠ 0 ∧
    1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b ≤ 4 / 5 ∧
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((2*cΓ) / ‖ζ‖) / b) ≤ 1 ∧
    Nonempty (JetKernelTreeShellControl (P.oldPair j) κ (infraredScale G.shell j) c₁ cΓ) ∧
    G.item5ShellControl j (P.toPrimitive.paired j) κWide (2*c₁) (2*cΓ) M := by
  intro ζ
  obtain ⟨_, hz, _, hs, hp⟩ := hP.2.2.2.2.2.2 j le_rfl
  obtain ⟨hlo, hhi⟩ := Item5PrescribedExpansion.ratio_norm_bounds (hz.trans hsmall)
  obtain ⟨hu, _, hw, _, _⟩ :=
    packet9_uniformDegreeReserves hb hΓ hdegree hlo hhi hlo hhi
  have hd : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((2*cΓ) / ‖ζ‖) / b) ≤ 1 := by
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ (17/16)^2)) hw
  refine ⟨fun e v w => ?_, hlo, hhi, norm_pos_iff.mp ((by norm_num : (0:ℝ) < 95 / 96).trans_le hlo),
    hu, hd, ?_, P.pairedShellControl_of_oldPair_and_ratio_bound j hp (by norm_num)
      (hhi.trans (by norm_num))⟩
  · simpa only [zero_mul, Real.rpow_zero, mul_one] using hs e v w
  · cases hloc : G.loc with
    | taylor =>
      simp only [KernelChart.item5ShellControl, hloc] at hp
      exact hp.map fun S => S.lowerRate hκ hκWide
    | sine =>
      cases j with
      | zero =>
        simp only [KernelChart.item5ShellControl, hloc] at hp
        exact hp.map fun S => S.lowerRate hκ hκWide
      | succ j =>
        simp only [KernelChart.item5ShellControl, hloc] at hp
        exact hp.map fun S => S.shell.lowerRate hκ (hκWide.trans
          (le_mul_of_one_le_right (hκ.trans hκWide)
            (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num)))))

end TiltedIsing.Impl.RG.Weak51
end
