-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceScaleBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceScaleBudget
import Mathlib.Tactic

/-! # The three improved actual kernel estimates at a fixed scale -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Once the irrelevant and smoothed-scalar budgets hold, the actual
quadratic, quartic remainder, and marked source remainder have the
three improved dimensional bounds. The bare
quartic and source contributions are their orders one and zero. -/
theorem referenceUV_torusImprovedSeries_le_of_scaleBudgets
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hh : 0 ≤ h) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B T₂ T₄ T₃ Y E : ℝ≥0∞)
    (hbare : referenceUV_torusOneSourceOrderMass 0 L hL M h n v κ ≤ B)
    (hedge : (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E)
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤
      Y*referenceUV_uvNormScale h)
    (hsmall : γ*128*Y ≤ 1/2) :
    let I := referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (referenceUV_torusSteinerInputMass L hL v M h n κ
        (referenceUV_fermionFugacity ε h))
    I ≤ ENNReal.ofReal (ρ^2/ε^2)*T₂ →
    I ≤ ENNReal.ofReal (ρ^2/ε^4)*T₄ →
    I ≤ ENNReal.ofReal (ρ^3/ε^2)*T₃ →
    let t (r : ℕ) := referenceUV_torusOneSourceOrderMass r L hL M h n v κ
    let U := 2*(B+γ*1024*ENNReal.ofReal C*T₃)
    let R := γ*(1024*ENNReal.ofReal C*T₃+128*U*Y)
    (∑' r, γ^(r+1)*referenceUV_torusNoSourceOrderMass (r+1) L hL M h n v κ (0 : Fin 2)) ≤
      (γ*(2*ENNReal.ofReal C*T₂))*ENNReal.ofReal ((2 : ℝ)^(-h)) ∧
    (∑' r, γ^(r+2)*referenceUV_torusNoSourceOrderMass (r+2) L hL M h n v κ (0 : Fin 4)) ≤
      (γ*(2*ENNReal.ofReal C*T₄+256*E*(2*U*R)))*referenceUV_uvNormScale h ∧
    (∑' r, γ^(r+1)*t (r+1)) ≤ R*referenceUV_uvNormScale h := by
  intro I h₂ h₄ h₃ t U R
  let s := referenceUV_uvNormScale h
  let A := ENNReal.ofReal C
  let Z := ENNReal.ofReal ((2 : ℝ)^(-h))
  have hs : s ≤ 1 := by
    unfold s referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hS₂ := referenceUV_torusTwoSourceFermionSeries_le_of_irrelevantMass
    L hL M h n v κ ε ρ hε hρ γ T₂ 2 (by decide) (by decide) h₂
  have hS₄ := referenceUV_torusTwoSourceFermionSeries_le_of_irrelevantMass
    L hL M h n v κ ε ρ hε hρ γ T₄ 4 (by decide) (by decide) h₄
  have hS₃ := referenceUV_torusThreeSourceQuadraticSeries_le_of_irrelevantMass
    L hL M h n v κ ε ρ hε hρ γ T₃ h₃
  have hpow₂ : ENNReal.ofReal ((2 : ℝ)^(-h*((2/2 : ℕ) : ℤ))) = Z := by unfold Z; norm_num
  have hpow₄ : ENNReal.ofReal ((2 : ℝ)^(-h*((4/2 : ℕ) : ℤ))) = s := by
    unfold s referenceUV_uvNormScale
    rw [show -h*((4/2 : ℕ) : ℤ) = -2*h by norm_num; ring]
  rw [hpow₂] at hS₂
  rw [hpow₄] at hS₄
  have hsm : γ*128*(Y*s) ≤ 1/2 :=
    (mul_le_mul' le_rfl (mul_le_of_le_one_right' hs)).trans hsmall
  have hSource := referenceUV_torusOneSourceSeries_le_of_traceMass L hL M h n hM v hv hev
    C hC hbound κ hκ γ B (s*T₃) (Y*s) hbare hS₃ hY hsm
  dsimp only at hSource
  let U' := 2*(B+γ*(1024*A*(s*T₃)))
  have hU : U' ≤ U := by
    unfold U' U
    have hTs : s*T₃ ≤ T₃ := mul_le_of_le_one_left' hs
    calc
      _ ≤ 2*(B+γ*(1024*A*T₃)) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hTs)))
      _ = _ := by change 2*(B+γ*(1024*A*T₃)) = 2*(B+γ*1024*A*T₃); ac_rfl
  have hTot : (∑' r, γ^r*t r) ≤ U := hSource.1.trans hU
  have hR : (∑' r, γ^(r+1)*t (r+1)) ≤ R*s := by
    calc
      _ ≤ γ*(1024*A*(s*T₃)+128*U'*(Y*s)) := hSource.2
      _ ≤ γ*(1024*A*(s*T₃)+128*U*(Y*s)) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hU) le_rfl))
      _ = R*s := by unfold R; ring
  refine ⟨?_,?_,hR⟩
  · have H := referenceUV_torusQuadraticSeries_le_of_traceMass L hL M h n hM v hv hev
      C hC hbound κ hκ 0 γ (Z*T₂) hS₂
    exact H.trans_eq (by change γ*(2*A*(Z*T₂)) = (γ*(2*A*T₂))*Z; ac_rfl)
  · have H := referenceUV_torusQuarticRemainderSeries_le_of_traceMass L hL M h n hM v hv hev
      C hC hbound κ hκ 0 γ (s*T₄) U (R*s) hS₄ hTot hR
    dsimp only at H
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    calc
      _ ≤ γ*(2*A*(s*T₄)+256*e*(2*U*(R*s))) := H
      _ ≤ γ*(2*A*(s*T₄)+256*E*(2*U*(R*s))) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hedge) le_rfl))
      _ = _ := by
        change γ*(2*A*(s*T₄)+256*E*(2*U*(R*s))) = (γ*(2*A*T₄+256*E*(2*U*R)))*s
        ring

end TiltedIsing.Impl.RG
