-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryFiber
import Mathlib.Tactic

/-! # Joint retained-jet and position summation -/

public section

namespace TiltedIsing.Impl.RG

/-- The retained kernels assembled separately at each jet word have a
joint absolute mass bound in the word and the occurrence positions.
Each contracted history and each sampled history contributes to one
word only (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedWickFiber_jointMass_of_summable
    {ι L X : Type*} (jet : ι → L) (A : ι → ℝ) (B : ι × X → ℝ)
    (hA : Summable A) (hB : Summable B)
    {Y : Type*} (W : L → Y → ℂ) (weight : Y → ℝ) (hw : ∀ y, 0 ≤ weight y)
    (hW : ∀ α,
      Summable (fun y => weight y * ‖W α y‖) ∧
        (∑' y, weight y * ‖W α y‖) ≤
          (∑' i : {i // jet i = α}, A i.val) +
            (∑' u : {i // jet i = α} × X, B (u.1.val, u.2))) :
    Summable (fun u : L × Y => weight u.2 * ‖W u.1 u.2‖) ∧
      (∑' u : L × Y, weight u.2 * ‖W u.1 u.2‖) ≤
        (∑' i, A i) + ∑' u, B u := by
  let F (u : L × Y) := weight u.2 * ‖W u.1 u.2‖
  have hF (u : L × Y) : 0 ≤ F u := mul_nonneg (hw u.2) (norm_nonneg _)
  have hBudget := sourceRGRetainedWickFiber_mass_hasSum jet A B hA hB
  have hword := hBudget.summable.of_nonneg_of_le
    (fun α => tsum_nonneg (fun y => hF (α, y))) (fun α => (hW α).2)
  have hsum : Summable F := (summable_prod_of_nonneg hF).mpr
    ⟨fun α => (hW α).1, hword⟩
  refine ⟨hsum, ?_⟩
  change (∑' u, F u) ≤ _
  rw [hsum.tsum_prod]
  exact (hword.tsum_le_tsum (fun α => (hW α).2) hBudget.summable).trans_eq hBudget.tsum_eq

end TiltedIsing.Impl.RG
