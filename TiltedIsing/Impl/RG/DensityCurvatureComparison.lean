-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCurvatureTaggedPrice
public import TiltedIsing.Impl.RG.DensityCurvatureMarkedEndpoints
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
public import TiltedIsing.Impl.Reference.Geometric

import TiltedIsing.Impl.RG.DensityShortLagUnitBudget
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

/-- Comparing just the pairing tables in Item 5 pays the ordinary
interaction factor uniformly in the depth and birth shell. The budget
uses the original chronological switch activities. -/
theorem KernelChart.item5UnitComparison_with_ordinaryFactor_of_pairingChange
    (D : KernelChart) {c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ}
    (hItem5 : D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hκ₀ : 0 < κ₀)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) (hρ : 0 < ρ) (hEnd : 0 < Cend)
    (hCz : 0 ≤ Cz) (hCs : 0 < Cs) :
    ∃ κWide bWide δ₀ η₀ C : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ bWide ∧
      0 < δ₀ ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ (X Y : Item5PrescribedExpansion D) {δ η aIn : ℝ} {a : ℕ → ℝ} {j : ℕ},
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
        X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a j →
        X.ordinary = Y.ordinary → X.history = Y.history → (Y.history 0).2 = 0 →
        X.outgoing = Y.outgoing →
        ∀ k ≤ j, ∀ e v w v' w',
          ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
            C * δ * memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  obtain ⟨κWide, bWide, δ₀, η₀, C, hκ, hκ₀', hb, hδ, hη, hC, hBound⟩ :=
    D.item5UnitComparison_with_ordinaryFactor_of_untaggedCancellation hItem5
      hc₁ hcΓ hM hκ₀ hℓ hℓ₁ hρ hEnd hCz hCs
  refine ⟨κWide, bWide, δ₀, η₀, C, hκ, hκ₀', hb, hδ, hη, hC, ?_⟩
  intro X Y δ η aIn a j hδlo hδhi hηlo hηhi hX hY hDiff hOrd hHist hz hOut k hk e v w v' w'
  apply hBound X Y hδlo hδhi hηlo hηhi hX hY hDiff k hk e v w v' w'
  intro F
  exact Item5AddressFamily.sum_untagged_eq_zero_of_hasOrdinaryEndpoint
    (Item5Observation.addressChronological_unit_hasOrdinaryEndpoint_of_pairingChange
      X.toPrimitive Y.toPrimitive hOrd hHist hz hOut j k e v w v' w' F)

/-- The curvature-only unit comparison uses the original old-unit
line and entry prices. Erasing the prescribed sources allows the
endpoint activity to be set to zero on the common ordinary history. -/
theorem KernelChart.item5UnitComparison_with_ordinaryFactor_of_relativePairing
    (D : KernelChart) {c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ}
    (hItem5 : D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hκ₀ : 0 < κ₀)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) (hρ : 0 < ρ) (hEnd : 0 < Cend)
    (hCz : 0 ≤ Cz) (hCs : 0 < Cs) :
    ∃ κWide bWide δ₀ C : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ bWide ∧
      0 < δ₀ ∧ 0 < C ∧
      ∀ (X Y : Item5PrescribedExpansion D) {δ : ℝ} {j : ℕ} {a : ℕ → ℝ},
        0 ≤ δ → δ ≤ δ₀ →
        X.withoutSources.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j →
        Y.withoutSources.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j →
        X.ordinary = Y.ordinary → X.history = Y.history → X.outgoing = Y.outgoing →
        (∀ t ≤ j, 0 ≤ a t ∧ X.RelativePairing Y t κWide c₁ cΓ M (a t)) →
        ∀ k ≤ j, ∀ e v w v' w',
          ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
            C * δ * memory (1 / 4) j k * activities j (1 / 4) 0 a := by
  obtain ⟨κWide, bWide, δ₀, η₀, C, hκ, hκ₀', hb, hδ, hη, hC, hBound⟩ :=
    D.item5UnitComparison_with_ordinaryFactor_of_pairingChange hItem5
      hc₁ hcΓ hM hκ₀ hℓ hℓ₁ hρ hEnd hCz hCs
  refine ⟨κWide, bWide, δ₀, C, hκ, hκ₀', hb, hδ, hC, ?_⟩
  intro X Y δ j a hδlo hδhi hX hY hOrd hHist hOut hPair k hk e v w v' w'
  have hNorm : wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κWide bWide
      (infraredScale D.shell 0) ≤ ENNReal.ofReal 0 := by
    rw [hOrd]
    simp [wickJoinedNormAt, JetKernel.add, JetKernel.smul]
  have hHistBudget (t : ℕ) (ht : t ≤ j) : 0 ≤ a t ∧
      ‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
        ‖X.outgoing t - Y.outgoing t‖ ≤ a t := by
    simpa [hHist, hOut] using (hPair t ht).1
  have hBudget := X.withoutSources_differenceBudget_of_ordinary Y (ρ := ρ)
    le_rfl hNorm hHistBudget (fun t ht => (hPair t ht).2)
  have h := hBound X.withoutSources Y.withoutSources hδlo hδhi le_rfl hη.le hX hY hBudget
    hOrd hHist hY.1 hOut k hk e v w v' w'
  simpa only [Item5PrescribedExpansion.withoutSources_unitMatrix] using h

/-- A per-shell curvature price bounded at the eighth-power rate
gives a uniform unit bound with that rate and the quarter-power
memory of the birth shell. -/
theorem Item5PrescribedExpansion.norm_unitMatrix_sub_le_eighthRate_of_pairingActivity
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) {j k : ℕ}
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) {C δ B : ℝ} {a : ℕ → ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hPrice : ∀ t ≤ j, a t ≤ B * decay (1 / 8) ^ t)
    (hUnit : ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
      C * δ * memory (1 / 4) j k * activities j (1 / 4) 0 a) :
    ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
      (C * B / (1 - decay (1 / 8))) * δ * memory (1 / 4) j k * decay (1 / 8) ^ j := by
  have hr := decay_pos (1 / 8 : ℝ)
  have hs := decay_pos (1 / 4 : ℝ)
  have hsr : decay (1 / 4) < decay (1 / 8) := by
    apply (div_lt_one hr).mp
    rw [decay_div, show (1 / 4 : ℝ) - 1 / 8 = 1 / 8 by norm_num]
    exact decay_lt_one (by norm_num)
  have hAct : activities j (1 / 4) 0 a ≤ B * (decay (1 / 8) ^ j / (1 - decay (1 / 8))) := by
    simp only [activities, zero_mul, zero_add, memory, ← decay_pow]
    calc
      _ ≤ ∑ t ∈ Finset.range (j + 1), decay (1 / 4) ^ (j - t) * (B * decay (1 / 8) ^ t) := by
        apply Finset.sum_le_sum
        intro t ht
        exact mul_le_mul_of_nonneg_left (hPrice t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
          (pow_nonneg hs.le _)
      _ = B * ∑ t ∈ Finset.range (j + 1), decay (1 / 4) ^ (j - t) * decay (1 / 8) ^ t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hB
        simpa only [decay_div, show (1 / 4 : ℝ) - 1 / 8 = 1 / 8 by norm_num] using
          geometric_convolution_le hr hs.le hsr j
  refine hUnit.trans ((mul_le_mul_of_nonneg_left hAct ?_).trans_eq ?_)
  · unfold memory
    positivity
  · ring

end TiltedIsing.Impl.RG.Packet3
