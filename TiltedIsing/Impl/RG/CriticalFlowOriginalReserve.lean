-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # A common smallness radius for the original ordinary recursion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The original trim recurrence has room for its first positive-shell
seed and every later quadratic branch. The same cutoff in activity pays
both input branch caps and precedes each depth (Lemma 5.20 [`lem:running-curvature`]). -/
theorem physicalPacketFour_originalReserve (C : JetFlowConstants) :
    ∃ r > 0, ∀ e a₀ : ℝ, 0 ≤ a₀ → a₀ ≤ e → e ≤ r →
      ∃ i : ℝ, 0 ≤ i ∧ e ≤ 1/96 ∧
      let x := C.CLoc*e+i
      let lam := C.c₁/C.cΓ
      let T := (2 : ℝ)^(-(15/16 : ℝ)) + 4*C.cR*jetKernelOneStepSelfConstant*(Real.sqrt C.cΓ/C.ρ)^2
      lam*a₀ ≤ 1 ∧ lam*x ≤ 1 ∧
      C.cR*((6+4*jetKernelOneStepSelfConstant*(Real.sqrt C.cΓ/C.ρ)^2)*a₀) ≤ i ∧
      T*i+2*C.cR*lam*x^2 ≤ i := by
  let lam := C.c₁/C.cΓ
  let R := C.cR
  let J := jetKernelOneStepSelfConstant
  let w := (Real.sqrt C.cΓ/C.ρ)^2
  let q := (2 : ℝ)^(-(15/16 : ℝ))
  let T := q+4*R*J*w
  have hLam : 0 < lam := div_pos C.c₁_pos C.cΓ_pos
  have hR : 0 < R := by unfold R JetFlowConstants.cR; positivity [C.cS_pos,C.mom₁_pos,C.mom₂_pos]
  have hJ : 0 ≤ J := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hw : 0 ≤ w := sq_nonneg _
  have hT : T < 1 := by
    have hq : q ≤ jetFlowDecay := by
      unfold q jetFlowDecay
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hDecay : jetFlowDecay < 1 := by
      unfold jetFlowDecay
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h := C.self_reserve
    change 4*R*J*w ≤ (jetFlowDecay-q)/2 at h
    dsimp only [T]
    linarith
  let B := max 1 (R*(6+4*J*w))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let X := C.CLoc+B
  have hX : 0 < X := add_pos_of_nonneg_of_pos (by unfold JetFlowConstants.CLoc; positivity) hB
  let F := 2*R*lam*X^2
  have hF : 0 < F := by dsimp only [F]; positivity
  let r := min (1/96) (min (1/lam) (min (1/(lam*X)) ((1-T)*B/F)))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (div_pos (mul_pos (sub_pos.mpr hT) hB) hF)))
  refine ⟨r,hr,fun e a₀ ha₀ hae her => ?_⟩
  have he := ha₀.trans hae
  refine ⟨B*e,mul_nonneg hB.le he,her.trans (min_le_left _ _),?_⟩
  intro x lam' T'
  have hx : x = X*e := by dsimp only [x,X]; ring
  have h₁ : lam*a₀ ≤ 1 := by
    have h := (le_div_iff₀ hLam).mp (hae.trans (her.trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have h₂ : lam*x ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hLam hX)).mp (her.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [hx]
    simpa only [mul_comm e, mul_assoc] using h
  have h₃ : R*((6+4*J*w)*a₀) ≤ B*e := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hae (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  have h₄ : T*(B*e)+2*R*lam*x^2 ≤ B*e := by
    have h := (le_div_iff₀ hF).mp (her.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hMul := mul_le_mul_of_nonneg_right h he
    rw [hx]
    dsimp only [F] at hMul
    nlinarith only [hMul]
  exact ⟨h₁,h₂,h₃,h₄⟩

end TiltedIsing.Impl.RG.Packet3
