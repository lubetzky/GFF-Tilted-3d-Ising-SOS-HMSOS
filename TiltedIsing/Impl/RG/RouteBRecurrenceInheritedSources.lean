-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPreparedSide
public import TiltedIsing.Impl.RG.RouteBTestedCover
public import TiltedIsing.Impl.RG.RouteBTailPeriod

import all TiltedIsing.Impl.RG.RouteBPreparedSide
import Mathlib.Tactic

/-! # The tested unmarked sourced child in an inherited allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- An unmarked singleton child includes the local density leaf once.
Its price uses the one allocated test in the incoming field units. -/
theorem packet9SourcedCutoffInput_testedSingleton_le
    {D : KernelChart} {j : ℕ} (hj : j ≠ 0)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5Cutoff) (τ : ℝ) (U : Item5RemainderSlot → Item5AddressFamily)
    (A : Fin 1 → CoefficientRgEdge → ℂ) {κ b s C L : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hs : 0 < s) (hC : 0 ≤ C) (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C)
    (hA : Summable (fun e => ‖A 0 e‖)) (hL : (∑' e, ‖A 0 e‖) ≤ L) :
    packet9TestedPositiveCoverMass (packet9SourcedCutoffInput (D := D) H Γ F τ (fun _ => True) U)
      A κ b s ≤ ‖1 + KernelChart.z H‖ₑ *
      ENNReal.ofReal ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * L) +
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b s := by
  have h := packet9SourcedCutoffInput_testedCoverMass_le (D := D) H Γ F τ (fun _ => True) U A
    (κ := κ) hb hs.le
  refine h.trans ?_
  refine add_le_add_left (mul_le_mul_right ?_ _) _
  have hleaf := packet9TestedPositiveFieldMass_sourceLocal_le Γ A (κ := κ) (b := b) hs hC hΓ hA hL
  refine le_trans ?_ ((packet9TestedPositiveCoverMass_le _ A hκ hb hs.le).trans hleaf)
  apply le_of_eq
  congr 1
  funext word
  cases word with
  | nil => rfl
  | cons e rest =>
    cases rest <;> simp [hj]

/-- At least two allocated sources exclude the local density leaf.
The positive-field input of this child is bounded by its incoming
cutoff remainder. -/
theorem packet9SourcedCutoffInput_testedMany_le
    {D : KernelChart} {j m : ℕ} (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5Cutoff) (τ : ℝ) (U : Item5RemainderSlot → Item5AddressFamily)
    (A : Fin (m + 2) → CoefficientRgEdge → ℂ) {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    packet9TestedPositiveCoverMass (packet9SourcedCutoffInput (D := D) H Γ F τ (fun _ => True) U)
      A κ b s ≤
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b s := by
  have h := packet9SourcedCutoffInput_testedCoverMass_le (D := D) H Γ F τ (fun _ => True) U A
    (κ := κ) hb hs
  refine h.trans ?_
  simp [packet9TestedPositiveCoverMass, List.ofFn_succ]

/-- Charge the parent pins to the tested sourced-child activities, including
the singleton leaf when it is present in an unmarked input. The ordinary
children are absent from this product and retain their own budgets. -/
theorem packet9_testedMergerProduct_le_of_sourcedChildCaps {m r : ℕ}
    (D : InfraredShellData) (J l : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (mark : Option (Fin (r + 1))) (hmark : ∀ i, mark = some i → i ∈ Set.range owner)
    {θ : ℝ} (hθ : 2 * θ ≤ 1 / 4) (M : Fin (r + 1) → ENNReal)
    (cap : Fin (r + 1) → ℝ) (hcap : ∀ i, 0 ≤ cap i) :
    let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let W i := packet9RouteBSubwordWeight D θ J ((item5AllocationSlots owner i).length - 1)
      (if mark = some i then none else some 0) * decay (1 / 4) ^ l
    (∀ i ∈ active, M i ≤ ENNReal.ofReal (W i * cap i)) →
    ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) * (∏ i ∈ active, M i) ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight D θ J m (if mark.isSome then none else some 0) *
        decay (1 / 4) ^ l * ∏ i ∈ active, cap i) := by
  intro active p W hM
  let F := infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))
  have hs (n : ℕ) : 0 < infraredScale D n := div_pos D.dStar.property (by positivity)
  have hF : 0 ≤ F := Real.rpow_nonneg (hs _).le _
  have hW i : 0 ≤ W i := by
    unfold W packet9RouteBSubwordWeight
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hs _).le _) (by split <;> positivity))
      (pow_nonneg (decay_pos _).le _)
  have hweight := packet9_merger_testedSubwordWeights_le D J l owner mark hmark hθ
  calc
    _ ≤ ENNReal.ofReal F * ∏ i ∈ active, ENNReal.ofReal (W i * cap i) :=
      mul_le_mul_right (Finset.prod_le_prod hM) _
    _ = ENNReal.ofReal ((F * ∏ i ∈ active, W i) * ∏ i ∈ active, cap i) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hW i) (hcap i)),
        Finset.prod_mul_distrib, ← ENNReal.ofReal_mul hF, mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hweight (Finset.prod_nonneg (fun i _ => hcap i)))

end TiltedIsing.Impl.RG.Weak51
end
