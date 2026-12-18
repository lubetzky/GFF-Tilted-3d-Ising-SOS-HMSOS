-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingDegree
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedEngineering
import Mathlib.Tactic

/-! # Counted branching weight of the outgoing physical bilinear -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The sum of the outgoing bilinear majorants at fixed complete degrees
has the same retained-field cost as the ordinary branching bound. The
moment comparison contributes (C_{
m moment}s/2); the factor 4 is the
ratio of the incoming and outgoing shell areas (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBilinearOutgoing_selectionSum_le {r : ℕ}
    (d : Fin (r + 1) → ℕ) (E : Finset (Fin (r + 1) → ℕ))
    (k q : (Fin (r + 1) → ℕ) → ℕ)
    (hE : ∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧
      (∑ i, e i) = 2 * k e ∧ (∑ i, (d i + 2)) = 2 * q e + 2 * k e ∧ r ≤ q e)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i)
    {ρin ρout s L c₁ cΓ C b Cmoment : ℝ} (ζ : ℂ)
    (hρin : 0 < ρin) (hρout : 0 ≤ ρout) (hs : 0 < s) (hL : 0 ≤ L)
    (hcΓ : 0 < cΓ) (hc₁ : 0 ≤ c₁) (hmoment : 0 ≤ Cmoment) :
    let a := (ρout / ρin) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρin
    let lam := max C c₁ / cΓ
    let A i := (ρin * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * M i
    (∑ e ∈ E,
      (Cmoment * (s / 2)) *
        (4 * (ρout * Real.sqrt (s / 2)) ^ (2 * k e) * ‖ζ⁻¹‖ ^ k e) *
        ((r + 1).factorial : ℝ)⁻¹ *
        ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
          sourceRGBilinearOutgoingSelectionFactor d e s L c₁ cΓ C b * ∏ i, M i)) ≤
      (Cmoment * (s / 2)) * ((4 * L + 2) * (2 / b ^ 2)) *
        (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, A i) := by
  intro a τ lam A
  let cost (e : Fin (r + 1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ e i * τ ^ (d i + 2 - e i)
  let factor := (Cmoment * (s / 2)) * ((4 * L + 2) * (2 / b ^ 2)) *
    (4 * lam ^ r / ((r + 1).factorial : ℝ)) * ∏ i, A i
  have hmax : 0 ≤ max C c₁ := hc₁.trans (le_max_right _ _)
  have hlam : 0 ≤ lam := div_nonneg hmax hcΓ.le
  have hA (i : Fin (r + 1)) : 0 ≤ A i := by
    have := hM i
    dsimp only [A]
    positivity
  have hfactor : 0 ≤ factor := by
    have := Finset.prod_nonneg (s := Finset.univ) fun i _ => hA i
    dsimp only [factor]
    positivity
  have hcost (e) : 0 ≤ cost e := by
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
    dsimp only [cost]
    positivity
  have hsub : E ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)) := by
    intro e he
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ((hE e he).1 i))
  calc
    _ = ∑ e ∈ E, factor * cost e := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hle, hret, hdegree, hqr⟩ := hE e he
      have hpairs : ((∑ i, (d i + 2)) - ∑ i, e i) / 2 = q e := by
        rw [hdegree, hret]
        omega
      have hρ : ρout / ρin * ρin = ρout := div_mul_cancel₀ _ hρin.ne'
      have hpow :
          (ρout * Real.sqrt (s / 2)) ^ (2 * k e) * ‖ζ⁻¹‖ ^ k e =
            (a * (ρin * Real.sqrt s)) ^ (2 * k e) := by
        dsimp only [a]
        rw [show ρout / ρin * Real.sqrt (‖ζ⁻¹‖ / 2) * (ρin * Real.sqrt s) =
            ρout * Real.sqrt (‖ζ⁻¹‖ / 2) * Real.sqrt s by
          calc
            _ = (ρout / ρin * ρin) * Real.sqrt (‖ζ⁻¹‖ / 2) * Real.sqrt s := by ring
            _ = _ := by rw [hρ]]
        simp only [pow_mul _ 2 (k e), mul_pow _ _ 2, Real.sq_sqrt (by positivity : 0 ≤ s / 2),
          Real.sq_sqrt (by positivity : 0 ≤ ‖ζ⁻¹‖ / 2), Real.sq_sqrt hs.le]
        rw [← mul_pow]
        ring
      have heng := sourceRGBranchingAnchored_selection_engineering d e hle hret hdegree hqr
        M a ρin s (max C c₁) cΓ hρin hs hcΓ
      dsimp only at heng
      unfold sourceRGBilinearOutgoingSelectionFactor
      dsimp only
      rw [hpairs, show 4 * (ρout * Real.sqrt (s / 2)) ^ (2 * k e) * ‖ζ⁻¹‖ ^ k e =
        4 * (a * (ρin * Real.sqrt s)) ^ (2 * k e) by rw [mul_assoc, hpow]]
      calc
        _ = ((Cmoment * (s / 2)) * ((4 * L + 2) * (2 / b ^ 2)) * 4) *
            (((a * (ρin * Real.sqrt s)) ^ (2 * k e) / ((r + 1).factorial : ℝ)) *
              ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
                ((1 / ∏ i, ((d i + 2).factorial : ℝ)) *
                  ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
                    ((cΓ * s) ^ (q e - r) * (max C c₁ * s) ^ r))) * ∏ i, M i)) := by ring
        _ = _ := by rw [heng]; dsimp only [factor, lam, cost, τ, A]; ring
    _ ≤ ∑ e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)), factor * cost e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => mul_nonneg hfactor (hcost e)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold jetKernelOneStepCountedBranching
      rw [Nat.add_sub_cancel]
      dsimp only [factor, cost]
      ring

end TiltedIsing.Impl.RG
