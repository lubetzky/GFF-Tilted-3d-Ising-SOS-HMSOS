-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- With the degree weight already fixed, the inverse-row and
compensator bounds still follow from one common positive scale cap. -/
theorem uvSectionS8Short_memberScaleCaps_of_fixedDegreeWeight
    (ε : ConditionalRGDegreeParameter) {ρ Cint Cgram Cint' Cgram' Cpoint' cap : ℝ}
    (hρ : 0 < ρ) (hCint : 0 < Cint) (hCgram : 0 < Cgram)
    (hCint' : 0 < Cint') (hCgram' : 0 < Cgram') (hcap : 0 < cap)
    (hGram : 8 * Real.sqrt Cgram' ≤ ρ)
    (hτ₁ : 1 / Real.sqrt 2 + Real.sqrt Cgram / ρ ≤ 4 / 5)
    (hτ₂ : 1 / Real.sqrt 2 + 4 * (Real.sqrt Cgram / ρ) ≤ 1) :
    ∃ δ sCap : ℝ, 0 < δ ∧ 0 < sCap ∧ sCap ≤ cap ∧
      ∀ s b : ℝ, 0 < s → s ≤ sCap → b ≤ 1 →
        VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cgram Cint' Cgram' Cpoint' := by
  let b := 16 / ε.val
  let τ := Real.sqrt Cgram / ρ
  let ratio := Cint/Cgram
  let q := 2 * max (Cpoint'/Cgram') (Cint'/Cgram')
  let Cinv := 16 * Cint + Cint'
  let A := 6 + 4 * |jetKernelOneStepSelfConstant| * τ^2
  have hratio : 0 < ratio := div_pos hCint hCgram
  have hq : 0 < q := mul_pos (by norm_num)
    ((div_pos hCint' hCgram').trans_le (le_max_right _ _))
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := min (1/(4*(ratio+1))) (1/(2*(q+1)*(A+1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let J := 6 * ρ^2 + ρ^4
  have hJ : 0 < J := by dsimp [J]; positivity
  let u := (4*ρ)⁻¹
  have hu : 0 < u := inv_pos.mpr (mul_pos (by norm_num) hρ)
  let sCap := min cap (min 1 (min (u^2) (min (1/(8*(Cinv+1))) (δ/(2*J)))))
  have hS : 0 < sCap := lt_min hcap (lt_min one_pos
    (lt_min (sq_pos_of_pos hu) (lt_min (by positivity) (by positivity))))
  refine ⟨δ, sCap, hδ, hS, min_le_left _ _, ?_⟩
  intro s b' hs hsc hb'
  have hsm := hsc.trans (min_le_right _ _)
  have hs₁ : s ≤ 1 := hsm.trans (min_le_left _ _)
  have hsmall := hsm.trans (min_le_right _ _)
  have hsu : s ≤ u^2 := hsmall.trans (min_le_left _ _)
  have hsInv := (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsJ := (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsq : Real.sqrt s ≤ u := by
    simpa only [Real.sqrt_sq hu.le] using Real.sqrt_le_sqrt hsu
  have hρs : ρ * Real.sqrt s ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hsq hρ.le).trans_eq ?_
    dsimp [u]
    field_simp [hρ.ne']
  have hEinv : 1 ≤ ε.val⁻¹ := (one_le_inv₀ ε.property.1).2 ε.property.2.le
  have hb : 1 ≤ b := (le_div_iff₀ ε.property.1).2 (by linarith [ε.property.2])
  have hInv : 4 * Cinv * s ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*(Cinv+1))).mp hsInv
    nlinarith only [h, hs]
  have hJ' : J * s ≤ δ/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*J)).mp hsJ
    nlinarith only [h]
  refine ⟨hb', hs₁, hρs.trans ((by norm_num : (1/4 : ℝ) ≤ 1).trans hEinv), hJ', hInv,
    hGram, hτ₁, hτ₂, ?_, ?_⟩
  · change 2 * ρ * Real.sqrt s / min 1 b < 1
    rw [min_eq_left hb, div_one]
    linarith
  · intro S hSn hSδ
    let t := ratio*S/2
    let x := 4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t))
    have hratioS : ratio * S ≤ 1/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*(ratio+1))).mp
        (hSδ.trans (min_le_left _ _))
      nlinarith only [h, hSn]
    have ht : t ≤ 1/8 := by dsimp [t]; linarith
    have hdiv : 2*S*t/(1-t) ≤ 2*S := by
      apply (div_le_iff₀ (by linarith : 0 < 1-t)).mpr
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hx : x ≤ A*S := by
      have habs := mul_le_mul_of_nonneg_right (le_abs_self jetKernelOneStepSelfConstant)
        (show 0 ≤ 4*τ^2*S by positivity)
      dsimp only [x,A]
      linarith only [habs,hdiv]
    have hqS := (le_div_iff₀ (by positivity : 0 < 2*(q+1)*(A+1))).mp
      (hSδ.trans (min_le_right _ _))
    have hprod : q * A * S ≤ (q+1)*(A+1)*S :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hA.le
        (by linarith)) hSn
    refine ⟨hratioS, ?_⟩
    change q * x < 1
    have h := mul_le_mul_of_nonneg_left hx hq.le
    nlinarith only [h, hprod, hqS]

end TiltedIsing.Impl.RG.Packet3
