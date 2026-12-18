-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNativeSelected
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
import Mathlib.Tactic

/-! # Numerical reserve for the compensated absolute input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Select the degree weight before the outer scale. The ordinary endpoint
has an eventual allowance `δ / 2`. The remaining allowance pays the local
compensator at every chart parameter of norm at most `s`. A common line
constant `Cinv` at half scale pays the two reduced inverse row bounds. -/
theorem vacuumPlanar_selectedNumericalReserves
    (ε : ConditionalRGDegreeParameter) {Cint Cgram Cint' Cgram' Cpoint' Cinv cap : ℝ}
    (hCint : 0 < Cint) (hCgram : 0 < Cgram) (hCint' : 0 < Cint') (hCgram' : 0 < Cgram')
    (hCinv : 0 ≤ Cinv) (hcap : 0 < cap) :
    let b := 16 / ε.val
    ∃ ρ δ sCap : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < sCap ∧ sCap ≤ cap ∧
      8 * Real.sqrt Cgram' ≤ ρ ∧
      (let τ := Real.sqrt Cgram / ρ
       1 / Real.sqrt 2 + τ ≤ 4/5 ∧ 1 / Real.sqrt 2 + 4*τ ≤ 1) ∧
      ∀ s : ℝ, 0 < s → s ≤ sCap →
        s ≤ 1 ∧ ρ * Real.sqrt s ≤ ε.val⁻¹ ∧
        2 * ρ * Real.sqrt s / min 1 b < 1 ∧ 4 * Cinv * s ≤ 1/2 ∧
        (6 * ρ^2 + ρ^4) * s ≤ δ/2 ∧
        ∀ S : ℝ, 0 ≤ S → S ≤ δ →
          let τ := Real.sqrt Cgram / ρ
          let ratio := Cint/Cgram
          let t := ratio*S/2
          let x := 4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t))
          ratio*S ≤ 1/4 ∧ 2 * max (Cpoint'/Cgram') (Cint'/Cgram') * x < 1 := by
  intro b
  let ρ := max 1 (max (32 * Real.sqrt Cgram) (8 * Real.sqrt Cgram'))
  have hρ : 0 < ρ := zero_lt_one.trans_le (le_max_left _ _)
  let τ := Real.sqrt Cgram / ρ
  have hτ : τ ≤ 1/32 := by
    have h : 32 * Real.sqrt Cgram ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
    apply (div_le_iff₀ hρ).mpr
    linarith
  have h₂ : (1 : ℝ) / Real.sqrt 2 ≤ 3/4 := by
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hl : (4/3 : ℝ) ≤ Real.sqrt 2 := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h hp.le (by norm_num : (2 : ℕ) ≠ 0)
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hh
      norm_num at hh
    exact (div_le_iff₀ hp).mpr (by linarith)
  let ratio := Cint/Cgram
  let q := 2 * max (Cpoint'/Cgram') (Cint'/Cgram')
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
  have hu : 0 < u := by dsimp [u]; positivity
  let sCap := min cap (min 1 (min (u^2) (min (1/(8*(Cinv+1))) (δ/(2*J)))))
  have hS : 0 < sCap := lt_min hcap (lt_min one_pos
    (lt_min (sq_pos_of_pos hu) (lt_min (by positivity) (by positivity))))
  refine ⟨ρ, δ, sCap, hρ, hδ, hS, min_le_left _ _,
    (le_max_right _ _).trans (le_max_right _ _), ⟨by linarith, by linarith⟩, ?_⟩
  intro s hs hsc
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
    nlinarith only [h, hCinv, hs]
  have hJ' : J * s ≤ δ/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*J)).mp hsJ
    nlinarith only [h]
  refine ⟨hs₁, hρs.trans ((by norm_num : (1/4 : ℝ) ≤ 1).trans hEinv), ?_, hInv, hJ', ?_⟩
  · rw [min_eq_left hb, div_one]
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

