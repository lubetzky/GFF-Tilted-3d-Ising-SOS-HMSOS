-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBJoinedReserves

import Mathlib.Tactic

/-! # Combine the matched bounds at the exact Item 5 input weights -/

public section

open scoped ENNReal
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_relativePairing_mono {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d d' : ℝ} (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hdd : d ≤ d') (h : X.RelativePairing Y j κ c₁ cΓ M d) :
    X.RelativePairing Y j κ c₁ cΓ M d' := by
  unfold Item5PrescribedExpansion.RelativePairing at h ⊢
  dsimp only at h ⊢
  intro α β haxes
  obtain ⟨hL, hE⟩ := h α β haxes
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hc (α : Option (Fin 2)) (l : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s α l := by
    cases α <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  refine ⟨fun l m => ⟨(hL l m).1, (hL l m).2.trans ?_⟩, fun l m => (hE l m).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdd h₁) hs.le)
        (hc α l)) (hc β m)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdd hΓ) hs.le)
        (hc α l.1)) (hc β m.1)

private theorem routeB_twoThirds_le_decay : (2 / 3 : ℝ) ≤ decay (1/32) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ 1 / Real.sqrt 2 := (le_div_iff₀ hs).2 (by nlinarith [sq_nonneg (Real.sqrt 2 - 3/2)])
    _ = decay (1/2) := by
      rw [decay, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, one_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- Put the curvature and incoming-ratio allowances on the same uniform
dyadic scale as the other two-run differences. -/
theorem packet8RouteB_relativePairing_decay_of_curvature_and_ratio {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) {κ c₁ cΓ a A L : ℝ}
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (ha : 0 < a) (hA : 0 ≤ A)
    (μ : ℕ → ℝ) (hμ : ∀ j, μ j ≤ A * (2/3 : ℝ)^j)
    (hZ : ∀ j, ‖(X.history j).2 - (Y.history j).2‖ ≤ L * decay (1/32)^j)
    (hCov : ∀ j, X.RelativePairing Y j κ c₁ cΓ 1
      (2 * (μ j + (8/a) * ‖(Y.history j).2 - (X.history j).2‖) +
        4 * ‖(X.history j).2 - (Y.history j).2‖)) :
    ∀ j, X.RelativePairing Y j κ c₁ cΓ 1 ((2 * A + (16/a + 4) * L) * decay (1/32)^j) := by
  intro j
  apply routeB_relativePairing_mono X Y j h₁ hΓ zero_le_one _ (hCov j)
  rw [norm_sub_rev (Y.history j).2 (X.history j).2]
  have h := (hμ j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) routeB_twoThirds_le_decay j) hA)
  have hz := hZ j
  have hza := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 8 / a)
  calc
    _ ≤ 2 * (A * decay (1/32)^j + (8/a) * (L * decay (1/32)^j)) +
        4 * (L * decay (1/32)^j) := by linarith
    _ = _ := by ring

/-- The sum of the separately controlled costs gives the literal
`DifferenceBudget` used by the consumer. Its shell allowance is fixed
before the stopping depth. -/
theorem packet8RouteB_differenceBudget_of_matchedBounds {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) {κ b ρ Cend Cz Cs c₁ cΓ δ H S G : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hE : 0 ≤ Cend)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hH : 0 ≤ H) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0)
    (hY : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0)
    (hHist : ∀ j, ‖(X.history j).1 - (Y.history j).1‖ +
      ‖(X.history j).2 - (Y.history j).2‖ + ‖X.outgoing j - Y.outgoing j‖ ≤
        H * decay (1/32)^j)
    (hSource : ∀ j e v w, ‖X.source j e v w - Y.source j e v w‖ ≤ S * decay (1/32)^j)
    (hCov : ∀ j, X.RelativePairing Y j κ c₁ cΓ 1 (G * decay (1/32)^j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ J,
      X.DifferenceBudget Y κ b ρ c₁ cΓ 1 0 K (fun t => K * decay (1/32)^t) J := by
  let N := 2 * max δ Cend
  let K := N + H + S + G
  have hN : 0 ≤ N := mul_nonneg (by norm_num) (hδ.trans (le_max_left _ _))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hNK : N ≤ K := by dsimp [K]; linarith
  have hHK : H ≤ K := by dsimp [K]; linarith
  have hSK : S ≤ K := by dsimp [K]; linarith
  have hGK : G ≤ K := by dsimp [K]; linarith
  obtain ⟨hOrd, hEnd⟩ := packet8RouteB_endpointDifference_of_admissible X Y hb hδ hE hX hY
  refine ⟨K, hK, fun J => ⟨hK, hOrd.trans (ENNReal.ofReal_le_ofReal hNK),
    hEnd.trans (ENNReal.ofReal_le_ofReal hNK), fun t _ => ?_⟩⟩
  have hr := pow_nonneg (decay_pos (1/32)).le t
  refine ⟨mul_nonneg hK hr, (hHist t).trans (mul_le_mul_of_nonneg_right hHK hr), ?_, ?_⟩
  · intro e v w
    simp only [zero_mul, Real.rpow_zero, mul_one]
    exact (hSource t e v w).trans (mul_le_mul_of_nonneg_right hSK hr)
  · exact routeB_relativePairing_mono X Y t h₁ hΓ zero_le_one
      (mul_le_mul_of_nonneg_right hGK hr) (hCov t)

end TiltedIsing.Impl.RG.Packet3
