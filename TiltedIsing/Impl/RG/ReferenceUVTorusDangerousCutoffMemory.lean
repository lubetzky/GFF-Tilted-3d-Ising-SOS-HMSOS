-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarCutoffMemory
import Mathlib.Tactic

/-! # The actual dangerous-sector cutoff recurrence -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The normalized difference mass of the actual two torus cutoffs. -/
@[expose] noncomputable def referenceUV_torusNormalizedCutoffDifference
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ ε ρ : ℝ) (γ : ℝ≥0∞) : ℝ≥0∞ :=
  referenceUV_uvNormScale h * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
    (referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ (referenceUV_fermionFugacity ε h))

/-- The dangerous-sector cutoff recurrence for the actual anchored torus family. The
full-norm differences in the memory are at the common shell scales
and the unsummed upper-cutoff tail starts at the matching scale. -/
theorem referenceUV_torusDangerousDifference_le_of_shellMemory
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
    (h : ℤ) (n p : ℕ) (hh : 0 ≤ h) (hM : h+((n+p : ℕ) : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ ε ρ C C₀ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hpot : ∀ z, ‖v z‖ ≤ C₀)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (γ E V A Y B F N : ℝ≥0∞) (hγ : γ ≤ 1)
    (hNsmall : (1/32 : ℝ≥0∞)+ENNReal.ofReal (C/1000)*N ≤ 1)
    (hNsmall' : ENNReal.ofReal (C/1000)*N ≤ 1)
    (hYsmall : γ*128*Y ≤ 1/2)
    (hE : (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E)
    (hV : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V)
    (hEdge : ∀ k : ℤ, h < k → k ≤ M → ∀ ω,
      (∫⁻ z, referenceUV_torusShellEdgeMass L hL M k ω κ z ∂volume) ≤ ENNReal.ofReal (C*(2 : ℝ)^(-k)))
    (hB : ∀ (k : ℤ) (i : ℕ), h < k → k+(i : ℤ) ≤ M →
      referenceUV_uvNormScale k*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
        (referenceUV_torusSteinerInputMass L hL v M k i κ (referenceUV_fermionFugacity ε k)) ≤ N)
    (hA : ∀ i ∈ ({n,n+p} : Finset ℕ),
      (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h i v κ) ≤ A)
    (hY : ∀ i ∈ ({n,n+p} : Finset ℕ),
      (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h i v hv κ) ≤ Y)
    (hFree : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω) z -
        referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤
          F*referenceUV_uvNormScale (h+(n:ℤ)))
    (hTail : (∑' r, γ^r*referenceUV_torusFourSourceOrderMass r L hL M (h+(n:ℤ)) p v κ) ≤
      referenceUV_uvNormScale (h+(n:ℤ))*B) :
    let s := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let m := referenceUV_torusSteinerInputDifferenceMass L hL v M h (n+p) n κ (referenceUV_fermionFugacity ε h)
    let I := s*referenceUV_uvIrrelevantJointMass γ ζ m
    let Δ (k : ℤ) := referenceUV_torusNormalizedCutoffDifference L hL M k
      ((h+(n:ℤ)-k).toNat+p) (h+(n:ℤ)-k).toNat v κ ε ρ γ
    let c := ENNReal.ofReal C₀
    let S := 8*F+1152*c*V*(B+ENNReal.ofReal (ρ⁻¹^4))
    let a₂ := 2*c*ENNReal.ofReal ((ρ^2/ε^2)⁻¹)
    let a₄ := 2*c*ENNReal.ofReal ((ρ^2/ε^4)⁻¹)
    let a₃ := 1024*c*ENNReal.ofReal ((ρ^3/ε^2)⁻¹)
    let T := 2*(a₃+128*A)
    let K := ENNReal.ofReal (ε⁻¹^2)*a₂+
      ENNReal.ofReal (ε⁻¹^4)*(a₄+256*E*(T*A+A*T))+ENNReal.ofReal (ρ*ε⁻¹^2)*T
    s*referenceUV_uvDangerousJointMass γ ζ m ≤ γ*(K*(1+S))*
      (I+referenceUV_uvNormScale (h+(n:ℤ))+referenceUV_uvCutoffMemory n h Δ) := by
  intro s ζ m I Δ c S a₂ a₄ a₃ T K
  have hn : h+(n:ℤ) ≤ M := by omega
  have hy : γ*64*(Y+Y) ≤ 1/2 := by
    have he : γ*64*(Y+Y) = γ*128*Y := by ring
    exact he.le.trans hYsmall
  have hδ := referenceUV_torusSmoothedScalarDifferenceSeries_le_of_shellMemory L hL M h n p hh hn hM
    v hv hev C₀ hC₀ hpot κ ρ hκ hρ γ B F Y Y V hγ Δ hV hFree hTail
    (by
      intro k i hk he
      have hi : k+(i:ℤ) ≤ M := he.le.trans hn
      have hip : k+((i+p:ℕ):ℤ) ≤ M := by omega
      have H := referenceUV_torusNormalizedShell_scalar_difference_le L hL hL₁ M k (hh.trans hk.le)
        (i+p) i hip hi v hv κ ε ρ C hκ hε hC hsmall (hEdge k hk (by omega))
        γ N 4 1 hNsmall' (hB k (i+p) hk hip) (hB k i hk hi)
      refine H.trans ?_
      have hnat : (h+(n:ℤ)-k).toNat = i := by omega
      unfold Δ referenceUV_torusNormalizedCutoffDifference
      rw [hnat]
      exact mul_le_of_le_one_left' hNsmall)
    (hY n (by simp)) (hY (n+p) (by simp)) hy
  let X := referenceUV_uvNormScale (h+(n:ℤ))+referenceUV_uvCutoffMemory n h Δ
  have H := referenceUV_torusDangerousDifference_le_of_scalarMass L hL M h (n+p) n hh hM hn
    v hv hev C₀ hC₀ hpot κ ε ρ hκ hε hρ γ E A A Y (S*X) hγ hE
    (hA (n+p) (by simp)) (hA n (by simp)) (hY (n+p) (by simp)) hδ hYsmall
  have hIX : I+S*X ≤ (1+S)*(I+X) := by
    refine (add_le_add (show I ≤ I+X from le_add_right le_rfl)
      (mul_le_mul' le_rfl (show X ≤ I+X from le_add_left le_rfl))).trans_eq ?_
    ring
  calc
    _ ≤ γ*K*(I+S*X) := H
    _ ≤ γ*K*((1+S)*(I+X)) := mul_le_mul' le_rfl hIX
    _ = _ := by unfold X; ring

end TiltedIsing.Impl.RG
