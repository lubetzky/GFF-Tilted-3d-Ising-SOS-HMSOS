-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartFourier
import Mathlib.Tactic

/-! # Transport of the fixed correction to the native scale -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open scoped InnerProductSpace

/-- Measuring the same pairing at the half-scale costs at most a factor
of sixteen in line mass and thirty-two in the squared Gram constant.
The spatial exponent can be kept, since the distance weight decreases. -/
theorem movingNativeCorrection_treeShellControl_halfScale
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (h : JetKernelTreeShellControl g κ s c₁ cΓ) :
    Nonempty (JetKernelTreeShellControl g κ (s / 2) (16 * c₁) (32 * cΓ)) := by
  letI := h.normedGroup
  letI := h.innerSpace
  have hs := h.scale_pos
  have hs₂ : 0 < s/2 := half_pos hs
  have hκ := h.kappa_nonneg
  have hc₁ := h.line_pos
  have hcΓ := h.gram_pos
  have hweight (x : ℤ × ℤ) :
      jetKernelOneStepLineWeight κ (s/2) x ≤ jetKernelOneStepLineWeight κ s x := by
    unfold jetKernelOneStepLineWeight
    gcongr
    linarith
  have hsum (l m : JetLeg) :
      Summable (fun x => ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ (s/2) x) :=
    (h.line_summable l m).of_nonneg_of_le (fun x => by unfold jetKernelOneStepLineWeight; positivity)
      (fun x => mul_le_mul_of_nonneg_left (hweight x) (norm_nonneg _))
  have hgram (n : ℕ) (hn : n ≤ 2) :
      Real.sqrt (cΓ * s) * s^n ≤ Real.sqrt ((32*cΓ)*(s/2)) * (s/2)^n := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hr : Real.sqrt ((32*cΓ)*(s/2)) = 4*Real.sqrt (cΓ*s) := by
      rw [show 32*cΓ*(s/2) = 16*(cΓ*s) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
    rw [hr, show s^n = (2:ℝ)^n*(s/2)^n by rw [← mul_pow]; ring]
    have hf := mul_le_mul_of_nonneg_left (hpow.trans (by norm_num : (2 : ℝ)^2 ≤ 4))
      (Real.sqrt_nonneg (cΓ*s))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hf (pow_nonneg hs₂.le n)).trans_eq
      (by rw [mul_comm (Real.sqrt (cΓ*s)) 4])
  refine ⟨{
    gramSpace := h.gramSpace
    left := h.left
    right := h.right
    kappa_nonneg := h.kappa_nonneg
    scale_pos := hs₂
    line_pos := by positivity
    gram_pos := by positivity
    gram := h.gram
    left_bound := fun l => (h.left_bound l).trans (hgram _ l.1.2.property)
    right_bound := fun l => (h.right_bound l).trans (hgram _ l.1.2.property)
    line_summable := hsum
    line_bound := fun l m => ?_ }⟩
  let n := l.2.order + m.2.order
  have hl : l.2.order ≤ 2 := l.2.property
  have hm : m.2.order ≤ 2 := m.2.property
  have hn : n ≤ 4 := Nat.add_le_add hl hm
  have hpow : (2 : ℝ)^n ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans (by norm_num)
  calc
    _ ≤ ∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x :=
      (hsum l m).tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hweight x) (norm_nonneg _))
        (h.line_summable l m)
    _ ≤ c₁*s^n/s := h.line_bound l m
    _ ≤ 16*c₁*(s/2)^n/s := by
      rw [show s^n = (2:ℝ)^n*(s/2)^n by rw [← mul_pow]; ring]
      rw [← mul_assoc, mul_comm 16 c₁]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc₁.le) (pow_nonneg hs₂.le n)) hs.le
    _ ≤ 16*c₁*(s/2)^n/(s/2) :=
      div_le_div_of_nonneg_left (by positivity) hs₂ (by linarith)

end TiltedIsing.Impl.RG.Weak51

