-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousDifferenceNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceDifferenceSeries
import Mathlib.Tactic

/-! # The dangerous cutoff comparison from the actual trace equations -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The normalized exceptional cutoff difference is linear in
the irrelevant difference and the smoothed scalar difference,
with one explicit coupling factor. Substituting the four-source
memory bound gives the dangerous-sector bound. -/
theorem referenceUV_torusDangerousDifference_le_of_scalarMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (hh : 0 ≤ h) (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ E A A' Y D : ℝ≥0∞) (hγ : γ ≤ 1)
    (hE : (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E)
    (hA : (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h n v κ) ≤ A)
    (hA' : (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h p v κ) ≤ A')
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y)
    (hD : (∑' r, γ^r*referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h n p v hv κ) ≤ D)
    (hsmall : γ*128*Y ≤ 1/2) :
    let s := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let m := referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ (referenceUV_fermionFugacity ε h)
    let I := s*referenceUV_uvIrrelevantJointMass γ ζ m
    let c := ENNReal.ofReal C
    let a₂ := 2*c*ENNReal.ofReal ((ρ^2/ε^2)⁻¹)
    let a₄ := 2*c*ENNReal.ofReal ((ρ^2/ε^4)⁻¹)
    let a₃ := 1024*c*ENNReal.ofReal ((ρ^3/ε^2)⁻¹)
    let T := 2*(a₃+128*A')
    let K := ENNReal.ofReal (ε⁻¹^2)*a₂+
      ENNReal.ofReal (ε⁻¹^4)*(a₄+256*E*(T*A+A'*T))+ENNReal.ofReal (ρ*ε⁻¹^2)*T
    s*referenceUV_uvDangerousJointMass γ ζ m ≤ γ*K*(I+D) := by
  intro s ζ m I c a₂ a₄ a₃ T K
  let Z := I+D
  let c₂ := ENNReal.ofReal ((ρ^2/ε^2)⁻¹)
  let c₄ := ENNReal.ofReal ((ρ^2/ε^4)⁻¹)
  have hIZ : I ≤ Z := le_add_right le_rfl
  have hDZ : D ≤ Z := le_add_left le_rfl
  have hpow (q : ℕ) : ENNReal.ofReal ((2 : ℝ)^(-h*(q:ℤ))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (Int.natCast_nonneg q)))
  have hs : s ≤ 1 := by
    unfold s referenceUV_uvNormScale
    rw [show -2*h = -h*(2:ℤ) by ring]
    exact hpow 2
  have H₂ := referenceUV_torusTwoSourceFermionDifferenceSeries_le_of_irrelevantMass
    L hL M h n p v κ ε ρ hε hρ γ 2 (by decide) (by decide)
  have H₄ := referenceUV_torusTwoSourceFermionDifferenceSeries_le_of_irrelevantMass
    L hL M h n p v κ ε ρ hε hρ γ 4 (by decide) (by decide)
  have H₃ := referenceUV_torusOneSourceTraceDifferenceSeries_le_of_irrelevantMass
    L hL M h n p v hv C hC hbound κ ε ρ hκ hε hρ γ
  have h₂ : (∑' r, γ^r*referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ (0 : Fin 2)) ≤ c₂*Z :=
    H₂.trans (mul_le_mul' (mul_le_of_le_one_left' (hpow 1)) hIZ)
  have h₄ : (∑' r, γ^r*referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ (0 : Fin 4)) ≤ c₄*Z :=
    H₄.trans (mul_le_mul' (mul_le_of_le_one_left' (hpow 2)) hIZ)
  have h₃ : (∑' r, γ^r*referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ) ≤ a₃*Z :=
    H₃.trans (mul_le_mul' le_rfl ((mul_le_of_le_one_left' hs).trans hIZ))
  have hT : (∑' r, γ^r*referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ) ≤ γ*T*Z := by
    have H := referenceUV_torusOneSourceDifferenceSeries_le_of_traceMass L hL M h n p hn hp
      v hv hev κ hκ γ (a₃*Z) Y A' D h₃ hY hA' hD hsmall
    calc
      _ ≤ 2*γ*(a₃*Z+128*A'*D) := H
      _ ≤ 2*γ*(a₃*Z+128*A'*Z) := by gcongr
      _ = _ := by unfold T; ring
  have hT' : (∑' r, γ^r*referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ) ≤ T*Z :=
    hT.trans (mul_le_mul' (mul_le_of_le_one_left' hγ) le_rfl)
  have hQ : (∑' r, γ^r*referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ (0 : Fin 2)) ≤ γ*a₂*Z := by
    have H := referenceUV_torusQuadraticDifferenceSeries_le_of_traceMass L hL M h n p hn hp v hv hev
      C hC hbound κ hκ 0 γ (c₂*Z) h₂
    exact H.trans_eq (by change γ*(2*c*(c₂*Z)) = γ*(2*c*c₂)*Z; ac_rfl)
  have hU : (∑' r, γ^r*referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ (0 : Fin 4)) ≤
      γ*(a₄+256*E*(T*A+A'*T))*Z := by
    have H := referenceUV_torusQuarticDifferenceSeries_le_of_traceMass L hL M h n p hn hp
      v hv hev C hC hbound κ hκ 0 γ (c₄*Z) A A' (T*Z) h₄ hA hA' hT'
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    calc
      _ ≤ γ*(2*c*(c₄*Z)+256*e*((T*Z)*A+A'*(T*Z))) := H
      _ ≤ γ*(2*c*(c₄*Z)+256*E*((T*Z)*A+A'*(T*Z))) := by gcongr
      _ = _ := by change _ = γ*(2*c*c₄+256*E*(T*A+A'*T))*Z; ring
  have H := referenceUV_torusDangerousDifferenceMass_le_of_series L hL M h n p hh v hv
    κ ε ρ hε hρ γ _ _ _ hQ hU hT
  exact H.trans_eq (by unfold K Z; ring)

end TiltedIsing.Impl.RG
