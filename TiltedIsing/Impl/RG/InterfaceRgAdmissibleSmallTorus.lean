-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement
import TiltedIsing.Impl.Interface.QuotientCrossingCarrier
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Witness-scale dichotomy for compact positive slopes -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter
open scoped Classical

/-- The torus either admits the witness radius or has fewer tile codes than the witness cutoff. -/
def InterfaceRgWitnessScaleOrSmall (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Prop :=
  historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ ∨
    (Nat.card (PeriodicTile n Θ₁ Θ₂) : ℝ) < interfaceHistoryBudget β

private theorem periodicTile_card (n Θ₁ Θ₂ : ℕ+) :
    Nat.card (PeriodicTile n Θ₁ Θ₂) = 6 * torusArea n Θ₁ Θ₂ := by
  rw [Nat.card_prod]
  change Nat.card (DiagonalTorus n Θ₁ Θ₂ × Bool) * Nat.card (Fin 3) = _
  rw [Nat.card_prod, diagonalTorus_card]
  simp
  <;> ring

/-- Uniformly over a compact slope range, any torus too small for the witness radius
has fewer tile codes than the minimum interface witness size. -/
theorem interfaceRgWitnessScaleOrSmall_eventually (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∀ n Θ₁ Θ₂ : ℕ+,
      ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K → InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ := by
  obtain ⟨_, C, _, _, hC, hslopes⟩ := compactPositiveSlopes_bounds K hK
  have hc : 0 < interfaceCoverc := interfaceCover_spec.2.1
  let A : ℝ := 6 * (1 + 2 * C) * (6 / interfaceCoverc) ^ 2
  have hdiv : ∀ᶠ β : ℝ in atTop, A < β ^ (12 / 25 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 12 / 25)).eventually_gt_atTop A
  filter_upwards [hdiv, eventually_ge_atTop (1 : ℝ)] with β hβ hβ₁
  intro n Θ₁ Θ₂ hK'
  by_cases hs : historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂
  · exact Or.inl hs
  right
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hp : 1 ≤ β ^ (1 / 100 : ℝ) := Real.one_le_rpow hβ₁ (by norm_num)
  have hceil : historyRadius β ≤ 2 * β ^ (1 / 100 : ℝ) := by
    unfold historyRadius
    linarith [Nat.ceil_lt_add_one (show 0 ≤ β ^ (1 / 100 : ℝ) from Real.rpow_nonneg hβ₀ _)]
  have hn : (0 : ℝ) < n := by positivity
  have hns : (n : ℝ) ≤ (6 / interfaceCoverc) * β ^ (1 / 100 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third n Θ₁ Θ₂) hc.le
    have hh := (h.trans (le_of_lt (lt_of_not_ge hs))).trans hceil
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    linarith
  have hθ₁ := (div_le_iff₀ hn).mp (hslopes _ hK').2.1
  have hθ₂ := (div_le_iff₀ hn).mp (hslopes _ hK').2.2
  have harea : (torusArea n Θ₁ Θ₂ : ℝ) ≤ (1 + 2 * C) * (n : ℝ) ^ 2 := by
    unfold torusArea
    push_cast
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) + C * n + C * n) :=
        mul_le_mul_of_nonneg_left (by linarith) hn.le
      _ = _ := by ring
  have hpow : (β ^ (1 / 100 : ℝ)) ^ 2 = β ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_mul_natCast hβ₀]
    norm_num
  have hprod : β ^ (12 / 25 : ℝ) * β ^ (1 / 50 : ℝ) = Real.sqrt β := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hβ₁), Real.sqrt_eq_rpow]
    norm_num
  have hsq : (n : ℝ) ^ 2 ≤ ((6 / interfaceCoverc) * β ^ (1 / 100 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hn.le hns _
  calc
    (Nat.card (PeriodicTile n Θ₁ Θ₂) : ℝ) = 6 * (torusArea n Θ₁ Θ₂ : ℝ) := by
      rw [periodicTile_card]
      push_cast
      rfl
    _ ≤ (6 * (1 + 2 * C)) * (n : ℝ) ^ 2 := by linarith
    _ ≤ A * β ^ (1 / 50 : ℝ) := by
      calc
        _ ≤ (6 * (1 + 2 * C)) * ((6 / interfaceCoverc) * β ^ (1 / 100 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by rw [mul_pow, hpow]; dsimp [A]; ring
    _ < Real.sqrt β := by
      rw [← hprod]
      exact mul_lt_mul_of_pos_right hβ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hβ₁) _)
    _ ≤ interfaceHistoryBudget β := by
      have hb : Real.sqrt β ≤ historyBudget β := Nat.le_ceil _
      rw [interfaceHistoryBudget]
      linarith [Real.sqrt_nonneg β]

end TiltedIsing.Impl.RG
end
