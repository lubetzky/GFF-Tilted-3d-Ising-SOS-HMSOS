-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPrintedQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPrintedQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import Mathlib.Tactic

/-! # The conserving quartic germ of a prescribed printed successor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Construct the conserving quartic germ from the finite raw receiving
kernel. Its value at the origin includes the determinant of the finite
Majorana basis change and the cell anchor factor. -/
theorem printedQuartic_germ_of_chargeForm (D : InfraredShellData) {a : ℝ} {j : ℕ}
    {s : ShellHistory j} {V : Action (j + 1)} (hV : Functional.Step a j s V)
    (K : JetKernel chartCellFermi) {κ b t : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ q : Probe (j + 1) 4, K.lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4, V 1 (preparedParentChargeProbe q γ)) :
    ∃ F : FreeMomenta 3 → ℂ, HasConservingGerm (V 1) id F ∧ F 0 = 2 * K.symbol 3 id 0 := by
  classical
  let I := Fin 4 → Fin 4
  have heach (α : I) : ∃ F : (Fin 4 → Momentum) → ℂ, Continuous F ∧
      (∀ q : Probe (j + 1) 4, q.color = id →
        quarticChargeWeight α * K.lowForm 2 (preparedParentCellProbe D (printedInverseChargeProbe q α)) =
          torusPairing q F) ∧
      F 0 = quarticChargeWeight α * ((printedPreparedFibreFactor 4 / 2) * K.symbol 3 α 0) := by
    by_cases hw : quarticChargeWeight α = 0
    · exact ⟨0, continuous_const, by simp [hw, torusPairing], by simp [hw]⟩
    obtain ⟨F, hF, hq, h0⟩ := printedQuarticChargeGerm D (j := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) K α
      (quarticCharge_reciprocal α hw) (fun m => hK.pinned_summable hκ hb ht 2 (fun i => (α i, m i)))
    refine ⟨fun k => quarticChargeWeight α * F k, hF.const_mul _, ?_, by simp only [h0]⟩
    intro q hc
    rw [hq q hc, torusPairing_const_mul]
  choose F hF hq h0 using heach
  let G (k : Fin 4 → Momentum) := (printedPreparedFibreFactor 4)⁻¹ * ∑ α, F α k
  have hG : HasConservingGerm (V 1) id (G ∘ conservingMomenta) := by
    apply hasConservingGerm_torusPairing_of_color (n := 3) sum_fermiPoint_quartic
      ((continuous_finsetSum _ (fun α _ => hF α)).const_mul _)
    intro q hc
    have htest := printedInverseChargeProbe_of_step hV 1 q
    have htest' : (∑ α : I, quarticChargeWeight α *
        ∑ γ : I, V 1 (preparedParentChargeProbe (printedInverseChargeProbe q α) γ)) = V 1 q := by
      simpa only [hc, quarticChargeWeight, id_eq] using htest
    have hs : (∑ α : I, torusPairing q (F α)) = printedPreparedFibreFactor 4 * V 1 q := by
      calc
        _ = ∑ α : I, printedPreparedFibreFactor 4 * (quarticChargeWeight α *
            ∑ γ : I, V 1 (preparedParentChargeProbe (printedInverseChargeProbe q α) γ)) := by
          apply Finset.sum_congr rfl
          intro α _
          rw [← hq α q hc, hform, mul_left_comm]
        _ = _ := by rw [← Finset.mul_sum, htest']
    change V 1 q = torusPairing q G
    unfold G
    rw [torusPairing_const_mul, torusPairing_finset_sum q Finset.univ F (fun α _ => hF α), hs]
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num [printedPreparedFibreFactor_four]), one_mul]
  have hg : G 0 = 2 * K.symbol 3 id 0 := by
    unfold G
    have hs : (∑ α, F α 0) =
        (printedPreparedFibreFactor 4 / 2) * (∑ α, quarticChargeWeight α * K.symbol 3 α 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => (h0 α).trans (mul_left_comm _ _ _)
    rw [hs, quarticCharge_weighted_symbol_zero]
    norm_num [printedPreparedFibreFactor_four]
    ring
  refine ⟨G ∘ conservingMomenta, hG, ?_⟩
  rw [Function.comp_apply, conservingMomenta_zero, hg]

end TiltedIsing.Impl.Reference.GMT17Printed
