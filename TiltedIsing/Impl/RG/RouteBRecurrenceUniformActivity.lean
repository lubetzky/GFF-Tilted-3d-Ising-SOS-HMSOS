-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformScales

import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Observation-scale local prices and small activities -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

/-- The local source price uses the sampled mass bound at every tail
shell with one constant independent of the dilation and depth. -/
theorem packet9_observationLocalPrice_le
    (D : InfraredShellData) (J l : ℕ) {k B N : ℝ}
    (hB : 0 ≤ B) (hN : N ≤ B * k) (hJ : k * infraredScale D J < 2) :
    infraredScale D (J+l) * N ≤ (2 * B) * decay (1 / 4) ^ l := by
  have hs : 0 < infraredScale D J := div_pos D.dStar.property (by positivity)
  have hscale : infraredScale D (J+l) = infraredScale D J * (1/2 : ℝ)^l := by
    unfold infraredScale
    rw [pow_add, div_mul_eq_div_div, one_div_pow]
    ring
  have hhalf : (1/2 : ℝ) ≤ decay (1/4) := by
    unfold decay
    rw [show (1/2 : ℝ) = (2:ℝ)^(-1:ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hscale]
  calc
    _ ≤ (infraredScale D J * (1/2 : ℝ)^l) * (B*k) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = (B * (k * infraredScale D J)) * (1/2 : ℝ)^l := by ring
    _ ≤ (2*B) * (1/2 : ℝ)^l := by
      rw [mul_comm 2 B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ.le hB) (by positivity)
    _ ≤ (2*B) * decay (1/4)^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hhalf _) (by positivity)

/-- One positive cutoff for ordinary relative activities also leaves
a separate fraction of the propagation gap for the ordinary branch. -/
theorem packet9_uniformActivityThreshold {ε Cz H lam α ell : ℝ}
    (hε : 0 < ε) (hCz : 0 ≤ Cz) (hH : 0 ≤ H) (hlam : 0 ≤ lam)
    (hα : α < decay (1/4)) (hell : 0 < ell) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
      max δ (Cz*δ^2) ≤ min (1/96) (1 - (2 : ℝ)^(-(2*ell))) ∧
      H*δ ≤ 1 ∧ lam*(H*δ) ≤ 1 ∧
      lam*(H*δ)/2 ≤ (decay (1/4)-α)/16 := by
  let gap := decay (1/4)-α
  have hg : 0 < gap := sub_pos.mpr hα
  let Q := 1 + H + lam*H + 96*Cz
  have hQ : 0 < Q := by unfold Q; positivity
  let β := min (1/96 : ℝ) (1 - (2 : ℝ)^(-(2*ell)))
  have hβ : 0 < β := lt_min (by norm_num)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hell])))
  let w := min β (gap/8)
  have hw : 0 < w := lt_min hβ (by positivity)
  have hwβ : w ≤ β := min_le_left _ _
  have hw₁ : w ≤ 1 := hwβ.trans ((min_le_left _ _).trans (by norm_num))
  have hwg : w ≤ gap/8 := min_le_right _ _
  let δ₀ := min ε (min 1 (w/Q))
  refine ⟨δ₀, lt_min hε (lt_min zero_lt_one (by positivity)), min_le_left _ _, ?_⟩
  intro δ hδ hδ₀
  have hδ₁ : δ ≤ 1 := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδQ : δ*Q ≤ w :=
    (le_div_iff₀ hQ).1 (hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδC : δ*(96*Cz) ≤ w :=
    (mul_le_mul_of_nonneg_left (by unfold Q; nlinarith [mul_nonneg hlam hH]) hδ).trans hδQ
  have hδH : δ*H ≤ w :=
    (mul_le_mul_of_nonneg_left (by unfold Q; nlinarith [mul_nonneg hlam hH]) hδ).trans hδQ
  have hδL : δ*(lam*H) ≤ w :=
    (mul_le_mul_of_nonneg_left (by unfold Q; linarith) hδ).trans hδQ
  have hc : Cz*δ^2 ≤ Cz*δ := by
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]) hCz
  have hQ₁ : 1 ≤ Q := by unfold Q; nlinarith [mul_nonneg hlam hH]
  have hδw : δ ≤ w := (le_mul_of_one_le_right hδ hQ₁).trans hδQ
  have hCw : Cz*δ^2 ≤ w := hc.trans (by nlinarith [mul_nonneg hδ hCz])
  exact ⟨max_le (hδw.trans hwβ) (hCw.trans hwβ), by linarith [hδH.trans hw₁],
    by linarith [hδL.trans hw₁], by change lam*(H*δ)/2 ≤ gap/16; linarith [hδL.trans hwg]⟩

/-- The common predecessor degree reserve leaves room for the
ordinary branch of the inherited and untouched scalar fees. -/
theorem packet9_uniformSelfFee {b cΓ lam δo : ℝ}
    (hb : 0 < b) (hΓ : 0 ≤ cΓ) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hδo : lam * δo / 2 ≤ (decay (1/4) - decay (3/4)) / 16) :
    jetKernelOneStepSelfConstant * cΓ / b^2 + lam * δo / 2 ≤
      3 * (decay (1/4) - decay (3/4)) / 8 := by
  have hDpos := decay_pos (1/4 : ℝ)
  have hDpow : decay (1/4)^4 = (1/2 : ℝ) := by
    rw [decay_pow, show -(1/4 : ℝ) * (4 : ℕ) = -(1:ℝ) by norm_num]
    norm_num
  have hD : (5/6 : ℝ) ≤ decay (1/4) := by
    by_contra! h
    have hn := pow_lt_pow_left₀ h hDpos.le (show (4 : ℕ) ≠ 0 by decide)
    rw [hDpow] at hn
    norm_num at hn
  have hself : jetKernelOneStepSelfConstant ≤ 125 :=
    ciSup_le jetKernelOneStep_self_sequence_bound
  have hΓb : cΓ / b^2 ≤ (9/400 : ℝ)^2 := by
    rw [← Real.sq_sqrt hΓ, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hdegree]) _
  have hCost : jetKernelOneStepSelfConstant * cΓ / b^2 ≤ (125 : ℝ) * (9/400 : ℝ)^2 := by
    rw [mul_div_assoc]
    exact mul_le_mul hself hΓb (by positivity) (by norm_num)
  linarith only [hD, decay_three_quarters_le, hCost, hδo]

end TiltedIsing.Impl.RG.Weak51
end
