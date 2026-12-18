-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSlottedDifference
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWeight
import Mathlib.Tactic

/-! # A covariance change with fixed receiving rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Changing a signed BBF factor while keeping the receiving rows fixed
charges the scalar difference once, with one weighted mass per slot. -/
theorem physicalT3_uvSlottedScalar_sub_norm_of_sameReadout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (e : Fin m → Q[Γ]) (z : Fin (n+2) → Q[Γ])
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4)
    (recv : Fin (n+2) → Fin 2 → Q[Γ] → ℂ) (b c : ℂ) :
    let L (w : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (w i), JetMultiIndex.zero)
    let F A (w : Fin (n+2) → Fin 2) (x : Fin (n+2) → Q[Γ]) :=
      A * ∏ i, recv i (w i) (x i - z i)
    let R A a x := ((n+2).factorial : ℂ) * Function.extend L (fun w => F A w x) (fun _ => 0) a
    let chart A := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n (R A)
    ‖chart b - chart c‖ ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) * ‖b-c‖ *
        ((ρ * Real.sqrt s)^(n+2) / s^2) *
        ∏ i, ∑ w : Fin 2, firstStepTorusWeightedNorm Γ (κ * Real.sqrt s) (recv i w) := by
  classical
  intro L F R chart
  let W x := Real.exp ((κ * Real.sqrt s) * Real.sqrt (infraredTorusDistance Γ x))
  let B := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) * ‖b-c‖ *
    ((ρ * Real.sqrt s)^(n+2) / s^2)
  have hnorm := sourcedJetChartOfDegree_slottedWord_sub_norm Γ e κ ρ s hρ hs label (F b) (F c)
  change ‖chart b - chart c‖ = _ at hnorm
  rw [hnorm]
  calc
    _ ≤ ∑ w : Fin (n+2) → Fin 2, ∑ x : Fin (n+2) → Q[Γ],
        B * ∏ i, W (x i) * ‖recv i (w i) (x i)‖ := by
      apply Finset.sum_le_sum
      intro w _
      let f (x : Fin (n+2) → Q[Γ]) :=
        (ρ * Real.sqrt s)^(n+2) / s^2 *
          (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) *
            ‖F b w x - F c w x‖)
      change (∑ x, f x) ≤ _
      rw [← Equiv.sum_comp (Equiv.addRight z) f]
      apply Finset.sum_le_sum
      intro x _
      change f (x + z) ≤ B * ∏ i, W (x i) * ‖recv i (w i) (x i)‖
      have hw := physicalT3_uvSourcedDiameterWeight_le_of_receivingDisplacements Γ e z x hκ hs.le
      simp only [f, F, Pi.add_apply, add_sub_cancel_right, ← sub_mul, norm_mul, norm_prod]
      rw [Finset.prod_mul_distrib]
      change _ ≤ B * ((∏ i, W (x i)) * ∏ i, ‖recv i (w i) (x i)‖)
      unfold B
      calc
        _ ≤ (ρ * Real.sqrt s)^(n+2) / s^2 *
              ((Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) *
                ∏ i, W (x i)) * (‖b-c‖ * ∏ i, ‖recv i (w i) (x i)‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))) (by positivity)
        _ = (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) *
            ‖b-c‖ * ((ρ * Real.sqrt s)^(n+2) / s^2)) *
            ((∏ i, W (x i)) * ∏ i, ‖recv i (w i) (x i)‖) := by ring
    _ = _ := by
      simp only [firstStepTorusWeightedNorm, ← Finset.mul_sum]
      congr 1
      rw [Fintype.prod_sum]
      simp_rw [Fintype.prod_sum]
      rfl

end TiltedIsing.Impl.RG.Packet3
