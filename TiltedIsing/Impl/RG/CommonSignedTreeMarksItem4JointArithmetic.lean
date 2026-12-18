-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreePayment

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # The simultaneous ordinary and marked degree reserves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Choose the degree floor for the enlarged Gram constant of the marked
births. At twice that weight the ordinary prefix retains its self-contraction
margin, with the same line counting parameter. See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem item4_choose_joint_degree (C cΓ : ℝ) (hC : 0 < C) (hcΓ : 0 < cΓ) :
    let q : ℝ := 24 / 25
    let G := ∑' n : ℕ, q ^ (n + 2)
    let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
    ∃ b : ℝ, 1 ≤ b ∧
      Real.sqrt (2 * cΓ) / (2 * b) ≤ 6 / 125 ∧
      Real.sqrt (2 * cΓ) / b ≤ 6 / 125 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * (2 * cΓ)) / b ≤ 4 / 5 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / b) ≤ 1 ∧
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / (2 * b) / q) ^ 2) * G ≤
        (1 - c) / 4 := by
  intro q G c
  obtain ⟨b, hb, hgram, hself⟩ := jetFlow_choose_degree (C * G / q ^ 2) ((5 / 4) * (2 * cΓ))
  have hb₀ := zero_lt_one.trans_le hb
  have hq : 0 < q := by norm_num [q]
  have hΓ : Real.sqrt (2 * cΓ) / b ≤ Real.sqrt ((5 / 4) * (2 * cΓ)) / b :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hb₀.le
  have hΓ' : Real.sqrt (2 * cΓ) / (2 * b) ≤ Real.sqrt (2 * cΓ) / b :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hb₀ (by linarith)
  have hζ : ‖((95 / 96 : ℝ) : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    norm_num
  have hmin : ‖((95 / 96 : ℝ) : ℂ)‖ = (95 / 96 : ℝ) := by norm_num [Complex.norm_real, Real.norm_eq_abs]
  have hRecip := (item4_positive_counting_degree_margin _ hζ b ((5 / 4) * (2 * cΓ)) (by linarith)).1
  rw [hmin] at hRecip
  have hG : 0 ≤ G := tsum_nonneg (fun n => pow_nonneg hq.le _)
  have hSelf₀ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  refine ⟨b, hb, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hcmp : (Real.sqrt (2 * cΓ) / (2 * b) / q) ^ 2 ≤
      (Real.sqrt ((5 / 4) * (2 * cΓ)) / b / (2 * q)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = Real.sqrt (2 * cΓ) / b / (2 * q) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hΓ (by positivity)
  calc
    _ ≤ C * (4 * jetKernelOneStepSelfConstant *
        (Real.sqrt ((5 / 4) * (2 * cΓ)) / b / (2 * q)) ^ 2) * G := by gcongr
    _ = (4 * (C * G / q ^ 2) * jetKernelOneStepSelfConstant *
        (Real.sqrt ((5 / 4) * (2 * cΓ)) / b) ^ 2) / 4 := by field_simp; ring
    _ ≤ (1 - c) / 4 := by
      have hd : jetFlowDecay ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      change 4 * (C * G / q ^ 2) * jetKernelOneStepSelfConstant *
        (Real.sqrt ((5 / 4) * (2 * cΓ)) / b) ^ 2 ≤ (jetFlowDecay - c) / 2 at hself
      have hc : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      linarith

/-- For a trimmed ordinary cap proportional to activity, the local
replacement, Taylor branching, sine branching and inherited replacement
tests hold at one positive threshold independent of shell depth. -/
theorem item4_choose_joint_birth_activity (A lam G₀ G L₀ L₁ L₂ C : ℝ)
    (hA : 0 < A) (hlam : 0 < lam) (hG₀ : 0 ≤ G₀) (hG : 0 ≤ G)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hC : 0 ≤ C) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      let m := A * e
      0 < m ∧
      lam * (G₀ * (2 * m + L₀ * e)) ≤ 1 ∧
      (2 * lam) * (G * (m + 3 * L₁ * e)) ≤ 1 ∧
      (2 * lam) * (3 * (L₂ * e) + G * m) ≤ 1 ∧
      lam * (G₀ * (2 * m + C * e)) ≤ 1 := by
  let K₀ := lam * (G₀ * (2 * A + L₀))
  let K₁ := (2 * lam) * (G * (A + 3 * L₁))
  let K₂ := (2 * lam) * (3 * L₂ + G * A)
  let K₃ := lam * (G₀ * (2 * A + C))
  have h₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have h₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have h₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have h₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  let K := 1 + K₀ + K₁ + K₂ + K₃
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨1 / K, by positivity, fun e he he₀ => ?_⟩
  have h := (le_div_iff₀ hK).mp he₀
  have htest (a : ℝ) (ha : a ≤ K) : a * e ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha he.le).trans (by linarith only [h])
  dsimp only
  refine ⟨mul_pos hA he, ?_, ?_, ?_, ?_⟩
  · calc
      _ = K₀ * e := by dsimp only [K₀]; ring
      _ ≤ 1 := htest _ (by dsimp only [K]; linarith)
  · calc
      _ = K₁ * e := by dsimp only [K₁]; ring
      _ ≤ 1 := htest _ (by dsimp only [K]; linarith)
  · calc
      _ = K₂ * e := by dsimp only [K₂]; ring
      _ ≤ 1 := htest _ (by dsimp only [K]; linarith)
  · calc
      _ = K₃ * e := by dsimp only [K₃]; ring
      _ ≤ 1 := htest _ (by dsimp only [K]; linarith)

end TiltedIsing.Impl.RG.Packet3
