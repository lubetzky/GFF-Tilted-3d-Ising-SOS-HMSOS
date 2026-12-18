-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AdmissibleExhaustion

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
import Mathlib.Tactic

/-! # Production prefix exhaustion on a reserve chosen before the data -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The common cutoff exhausts the ordinary and sourced production
prefixes and the singleton bilinear read on both charts. Its spatial and degree reserves and ordinary
smallness threshold are chosen before the prescribed expansion, depth
and source word. -/
theorem KernelChart.item5CenteredProduction_of_valid (D : KernelChart)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    {c₁ cΓ Cz M ρ Cend Cs κ₀ ℓ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs) (hκ₀ : 0 < κ₀)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) :
    ∃ κWide bWide ε : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ bWide ∧ 0 < ε ∧
      ∀ (P : Item5PrescribedExpansion D) {δ η : ℝ} {J : ℕ},
        0 ≤ δ → δ ≤ ε → 0 ≤ η →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        let X := P.toPrimitive
        (∀ j ≤ J + 1,
          (∀ n l x, Tendsto (fun F : Item5Cutoff => (X.centeredPrefix F.1 j).ordinary.value n l x)
            Item5Cutoff.exhaustion (𝓝 ((X.ordinaryRemainder j).value n l x))) ∧
          (∀ e n l x, Tendsto (fun F : Item5Cutoff => (X.centeredPrefix F.1 j).source e n l x)
            Item5Cutoff.exhaustion (𝓝 (X.sourcePrefix j e n l x)))) ∧
        (∀ j ≤ J, ∀ e v w,
          Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.bilinear e v w))
            Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.bilinear e v w)))) ∧
        (∀ j ≤ J, ∀ e : PosWord, ∀ K : ENNReal, K < ⊤ →
          (∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) →
          Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.scalar e))
            Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.scalar e)))) ∧
        (∀ j ≤ J, j ≠ 0 → ∀ e : PosWord, ∃ K : ENNReal, K < ⊤ ∧
          ∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) := by
  open Item5PrescribedExpansion in
  obtain ⟨cap, hcap, hExhaust⟩ := tendsto_centeredPrefix_of_admissible_and_commonPredecessors D hValid
  let κWide := min κ₀ (12 * cap)
  have hWide : 0 < κWide := lt_min hκ₀ (by positivity)
  obtain ⟨κ, τ, b, ε, B₀, hκ, hτ, hspace, hb, hε, hB₀, hdegree, hPred⟩ :=
    Item5PrescribedExpansion.sourceRemainder_commonPredecessors_of_admissible D
      h₁ hΓ hCz hM hρ hCend hCs hWide hℓ₀ hℓ hValid
  have hκcap : κ ≤ cap := by
    have h := min_le_right κ₀ (12 * cap)
    linarith only [h, hspace, hτ.le]
  have hLine : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide := by
    have hs : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    exact (mul_le_mul_of_nonneg_left hs (add_nonneg hκ.le hτ.le)).trans
      (by linarith only [hspace, hκ.le, hτ.le])
  refine ⟨κWide, 2 * b, ε, hWide, min_le_left .., by linarith only [hb], hε, ?_⟩
  intro P δ η J hδ hδε hη hP
  exact hExhaust P P hκ hκcap hτ.le (by linarith only [hspace, hκ.le]) hLine
    (by linarith only [hb]) hB₀ h₁ hΓ hM hρ hCs hδ hδε hη hdegree hP hP
    (Item5PrescribedExpansion.self_differenceBudget P κWide (2 * b) ρ c₁ cΓ M η J)
    (fun m => by
      obtain ⟨E, ET, _, _, S, ST, hS, hST, h⟩ := hPred m
      exact ⟨E, ET, S, ST, hS, hST, h⟩)

end TiltedIsing.Impl.RG.Packet3
