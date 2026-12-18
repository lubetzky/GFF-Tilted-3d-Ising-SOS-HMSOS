-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformCutoffBounds
public import TiltedIsing.Impl.RG.ReferenceUVUniformBudgetParameters
import Mathlib.Tactic

/-! # Uniform scale and coupling constants for the torus UV flow -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem ennreal_danger_budget_le (ε ρ a v e B₂ B₄ T₂ T₄ T₃ E₀ H γ d : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ) (ha : 0 ≤ a) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hB₂ : 0 ≤ B₂) (hB₄ : 0 ≤ B₄) (hT₂ : 0 ≤ T₂) (hT₄ : 0 ≤ T₄) (hT₃ : 0 ≤ T₃)
    (hE₀ : 0 ≤ E₀) (hH : 0 ≤ H) (hγ : 0 ≤ γ) (hd : 0 ≤ d)
    (V : ℝ≥0∞) (hV : V ≤ ENNReal.ofReal v) :
    let φ := fun (x : ℝ) => ENNReal.ofReal x
    let Y := 2*(4*E₀+γ*(576*a*v*H))
    let U := 2*(B₂+γ*1024*a*T₃)
    let R := γ*(1024*a*T₃+128*U*Y)
    γ*128*Y ≤ 1/2 →
    ε⁻¹^2*(γ*(2*a*T₂)) + ε⁻¹^4*(γ*B₄+γ*(2*a*T₄+256*e*(2*U*R))) +
      (ρ*ε⁻¹^2)*(B₂+R) ≤ d →
    let y := 2*(4*φ E₀+φ γ*(576*φ a*V*φ H))
    let u := 2*(φ B₂+φ γ*1024*φ a*φ T₃)
    let r := φ γ*(1024*φ a*φ T₃+128*u*y)
    φ γ*128*y ≤ 1/2 ∧
    φ (ε⁻¹^2)*(φ γ*(2*φ a*φ T₂)) +
      φ (ε⁻¹^4)*(φ γ*φ B₄+φ γ*(2*φ a*φ T₄+256*φ e*(2*u*r))) +
      φ (ρ*ε⁻¹^2)*(φ B₂+r) ≤ φ d := by
  intro φ Y U R hsmall hbudget y u r
  have hVt : V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have hVr : V.toReal ≤ v := by
    simpa only [ENNReal.toReal_ofReal hv] using (ENNReal.toReal_le_toReal hVt ENNReal.ofReal_ne_top).mpr hV
  let F (v : ℝ) := γ*128*(2*(4*E₀+γ*(576*a*v*H)))
  let G (v : ℝ) :=
    let y := 2*(4*E₀+γ*(576*a*v*H))
    let r := γ*(1024*a*T₃+128*U*y)
    ε⁻¹^2*(γ*(2*a*T₂)) + ε⁻¹^4*(γ*B₄+γ*(2*a*T₄+256*e*(2*U*r))) +
      (ρ*ε⁻¹^2)*(B₂+r)
  constructor
  · apply (ENNReal.toReal_le_toReal (by unfold φ y; finiteness) (by finiteness)).mp
    have hf : F V.toReal ≤ F v := by unfold F; gcongr
    have hf' : F V.toReal ≤ 1/2 := hf.trans hsmall
    unfold y φ
    simpa (disch := first | assumption | finiteness | positivity) [
      ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_ofReal, ENNReal.toReal_div, F] using hf'
  · apply (ENNReal.toReal_le_toReal (by
      unfold r u y φ
      repeat' first
        | exact ENNReal.ofReal_ne_top
        | exact hVt
        | exact ENNReal.ofNat_ne_top
        | refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
        | apply ENNReal.mul_ne_top) ENNReal.ofReal_ne_top).mp
    have hg : G V.toReal ≤ G v := by dsimp only [G, U]; gcongr
    have hg' : G V.toReal ≤ d := hg.trans hbudget
    unfold r u y φ
    simpa (disch := first
      | positivity
      | repeat' first
        | exact ENNReal.ofReal_ne_top
        | exact hVt
        | exact ENNReal.ofNat_ne_top
        | refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
        | apply ENNReal.mul_ne_top) only [
      ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_ofReal, ENNReal.toReal_ofNat, G, U] using hg'

/-- Uniform cutoff bounds on a fixed coupling disc. The input
bounds are uniform bounds for the potential and shells. The choice
of the coupling disc and source fugacity precedes the volume,
cutoff, scale and source order. -/
theorem referenceUV_torusUniformCutoffBounds_of_potentialBounds
    (κ ε C C₀ V E₀ E B₂ B₄ : ℝ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hV : 0 ≤ V)
    (hE₀ : 0 ≤ E₀) (hE : 0 ≤ E) (hB₂ : 0 ≤ B₂) (hB₄ : 0 ≤ B₄)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    let ρ := referenceUV_sourceRadius ε (C/1000) B₂
    0 < ρ ∧ ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0,
      4*ENNReal.ofReal (C/1000)*(ENNReal.ofReal K+ENNReal.ofReal d) ≤ (1/16 : ℝ≥0∞) ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
        (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v),
        (∀ z, v (-z) = v z) → (∀ z, ‖v z‖ ≤ C₀) →
        (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤
          ENNReal.ofReal V →
        (∫⁻ x, referenceUV_torusProductEdgeWeight L κ x *
          ‖v (referenceUV_toSquareTorus L (-x))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤
          ENNReal.ofReal E →
        (∀ (k : ℤ), 0 < k → k ≤ M → ∀ ω,
          (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤
            ENNReal.ofReal (C*(2 : ℝ)^(-k))) →
        (∀ (k : ℤ) (m : ℕ), 0 ≤ k → k+(m : ℤ) ≤ M → ∀ ω,
          (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
            ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M k m ω) z‖ₑ) ≤
              ENNReal.ofReal E₀*referenceUV_uvNormScale k) →
        (∀ (k : ℤ) (m : ℕ), 0 ≤ k → k+(m : ℤ) ≤ M →
          referenceUV_torusOneSourceOrderMass 0 L hL M k m v κ ≤ ENNReal.ofReal B₂) →
        (∀ (k : ℤ) (m : ℕ), 0 ≤ k → k+(m : ℤ) ≤ M →
          referenceUV_torusNoSourceOrderMass 1 L hL M k m v κ (0 : Fin 4) ≤ ENNReal.ofReal B₄) →
        ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ → ∀ (n : ℕ) (h : ℤ), 0 ≤ h → h+(n : ℤ) ≤ M →
          let mass := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
          let ζ := referenceUV_sourceFugacity ρ h
          let τ := referenceUV_uvNormScale h
          τ*referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ) ζ mass ≤ ENNReal.ofReal K ∧
            τ*referenceUV_uvJointMass (ENNReal.ofReal γ) ζ mass ≤ ENNReal.ofReal K+ENNReal.ofReal d := by
  have hlam : 0 ≤ C/1000 := by positivity
  let ρ := referenceUV_sourceRadius ε (C/1000) B₂
  obtain ⟨hρ,K,hK,d,hd,H,hH,T₂,hT₂,T₄,hT₄,T₃,hT₃,γ₀,hγ₀,hconst⟩ :=
    referenceUV_uniformBudgetParameters ε (C/1000) C₀ V E₀ E B₂ B₄
      hε hlam hC₀ hV hE₀ hE hB₂ hB₄
  obtain ⟨h0,h1,h2,h3,h4,h5,hrest⟩ := hconst
  have hStrong : 4*ENNReal.ofReal (C/1000)*(ENNReal.ofReal K+ENNReal.ofReal d) ≤ (1/16 : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    have H : 4*(C/1000)*(K+d) ≤ 1/16 := by nlinarith only [h0]
    simpa [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal, hlam, hK, hd.le] using H
  refine ⟨hρ,γ₀,hγ₀,K,hK,d,hd,hStrong,?_⟩
  intro L _ hL hL₁ M v hv hev hpotential hV' hE' hEdge hFree hBareSource hBareQuartic γ hγ hγ'
  obtain ⟨hy,hdang⟩ := hrest γ hγ hγ'
  obtain ⟨hy',hdang'⟩ := ennreal_danger_budget_le ε ρ C₀ V E B₂ B₄ T₂ T₄ T₃ E₀ H γ d
    hε hρ hC₀ hV hE hB₂ hB₄ hT₂ hT₄ hT₃ hE₀ hH hγ hd.le _ hV' hy hdang
  have H₀ : ENNReal.ofReal (C/1000)*(ENNReal.ofReal K+ENNReal.ofReal d) ≤ 1 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal, hlam, hK, hd.le] using h0.trans (by norm_num : (1/64:ℝ) ≤ 1)
  have H₁ : (5/8 : ℝ≥0∞)*ENNReal.ofReal K +
      2*ENNReal.ofReal (C/1000)*(ENNReal.ofReal K+ENNReal.ofReal d)^2 ≤ ENNReal.ofReal K := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa (disch := first | assumption | finiteness | positivity) [ENNReal.toReal_mul,
      ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_ofReal, ENNReal.toReal_div] using h1
  have H₂ : (1/32 : ℝ≥0∞)*(ENNReal.ofReal K+ENNReal.ofReal d) +
      ENNReal.ofReal (C/1000)*(ENNReal.ofReal K+ENNReal.ofReal d)^2/2 ≤ ENNReal.ofReal ρ^4*ENNReal.ofReal H := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa (disch := first | assumption | finiteness | positivity) [ENNReal.toReal_mul,
      ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_ofReal, ENNReal.toReal_div] using h2
  have hdet (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : K ≤ x*t) :
      ENNReal.ofReal K ≤ ENNReal.ofReal x*ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul hx]
    exact ENNReal.ofReal_le_ofReal hxt
  exact referenceUV_torusUniformCutoffBounds_of_budgets L hL hL₁ M v hv hev
    κ ε ρ C C₀ hκ hε hρ hC hC₀ hpotential hsmall
    (ENNReal.ofReal γ) (ENNReal.ofReal K) (ENNReal.ofReal d) (ENNReal.ofReal H)
    (ENNReal.ofReal E₀) (ENNReal.ofReal E) (ENNReal.ofReal B₂) (ENNReal.ofReal B₄)
    (ENNReal.ofReal T₂) (ENNReal.ofReal T₄) (ENNReal.ofReal T₃)
    hEdge hFree hE' hBareSource hBareQuartic H₀ H₁ H₂ hy'
    (hdet _ _ (by positivity) hT₂ h3) (hdet _ _ (by positivity) hT₄ h4)
    (hdet _ _ (by positivity) hT₃ h5) hdang'

end TiltedIsing.Impl.RG
