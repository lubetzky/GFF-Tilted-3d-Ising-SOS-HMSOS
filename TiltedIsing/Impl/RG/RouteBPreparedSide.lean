-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedChildren

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegularChild
import Mathlib.Tactic

/-! # The prepared, tested sourced child on either side -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The unselected sourced child consists of its cutoff remainder and,
at order one, the local density leaf tagged at the current shell.
The inverse normalization already charged in the colour count is
restored on this leaf. Only its degree-two factor survives. -/
theorem packet9SourcedCutoffInput_testedCoverMass_le
    {D : KernelChart} {m j : ℕ} (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (C : Item5RemainderSlot → Item5AddressFamily) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let V : SourceWord → Raw := fun e => match e with
      | [f] => if j ≠ 0 ∧ keep [] then sourceLocal f (Γ f) else fun _ _ _ => 0
      | _ => fun _ _ _ => 0
    packet9TestedPositiveCoverMass (packet9SourcedCutoffInput (D := D) H Γ F τ keep C) A κ b s ≤
      ‖1 + KernelChart.z H‖ₑ * packet9TestedPositiveCoverMass V A κ b s +
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ keep C) A κ b s := by
  intro V
  let ζ := 1 + KernelChart.z H
  let U := packet9SourcedCutoffInput (D := D) H Γ F τ keep C
  let R := packet9RemainderCutoffKernel D F τ keep C
  have hleaf (q : ℕ) (e : Fin (m + 1) → CoefficientRgEdge)
      (l : Fin (2 * (q + 1)) → JetLeg) (x : Fin (2 * (q + 1)) → Pt) :
      (if keep [] then ‖ζ ^ ((2 * (q + 1)) / 2)‖ *
        ‖(Item5CenteredState.localState D).prepared H Γ (List.ofFn e) (2 * (q + 1)) l x‖ else 0) =
        ‖ζ‖ * ‖V (List.ofFn e) (2 * (q + 1)) l x‖ := by
    rw [List.ofFn_succ]
    cases m with
    | zero =>
      simp only [List.ofFn_zero]
      by_cases hj : j = 0
      · simp [V, hj, Item5CenteredState.prepared, Item5CenteredState.localState,
          KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize]
      · by_cases hk : keep []
        · cases q <;> simp [V, hj, hk, Item5CenteredState.prepared, Item5CenteredState.localState,
            KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize, sourceLocal, liftBilinear,
            sourceRGRawSector]
        · simp [V, hk]
    | succ m =>
      rw [List.ofFn_succ]
      simp [V, Item5CenteredState.prepared, Item5CenteredState.localState, KernelChart.sourceInput,
        sourceRGRawAdd, sourceRGRawNormalize]
  change packet9TestedPositiveCoverMass U A κ b s ≤
    ‖ζ‖ₑ * packet9TestedPositiveCoverMass V A κ b s + packet9TestedPositiveCoverMass R A κ b s
  unfold packet9TestedPositiveCoverMass
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  let n := 2 * (q + 1)
  let w := b ^ n / n.factorial * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
    ∏ i, ‖A i (e i)‖
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hnorm : ‖U (List.ofFn e) n l x‖ =
      ‖ζ‖ * ‖V (List.ofFn e) n l x‖ + ‖R (List.ofFn e) n l x‖ := by
    unfold U packet9SourcedCutoffInput
    rw [Complex.norm_real, Real.norm_of_nonneg (by split <;> positivity), hleaf]
  have hleft : ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * w) =
      ‖ζ‖ₑ * ENNReal.ofReal (‖V (List.ofFn e) n l x‖ * w) +
        ENNReal.ofReal (‖R (List.ofFn e) n l x‖ * w) := by
    rw [hnorm, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
      mul_assoc, ENNReal.ofReal_mul (norm_nonneg ζ), ofReal_norm]
  simpa only [w, n, mul_assoc] using hleft.le

end TiltedIsing.Impl.RG.Weak51
end
