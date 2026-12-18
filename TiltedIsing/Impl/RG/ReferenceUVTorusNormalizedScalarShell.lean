-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedShell
import Mathlib.Tactic

/-! # Scale-normalized estimates for scalar source increments -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The scale-normalized scalar norm at one positive source order. -/
@[expose] noncomputable def referenceUV_uvScalarMass {q : ℕ}
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (γ ζ : ℝ≥0∞) (h : ℤ)
    (K : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  referenceUV_uvNormScale h * ∑' r, γ^r * ζ^q * ∑ χ, ∑ α,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(K r χ α).variation

set_option backward.isDefEq.respectTransparency false in
/-- The scalar increment bound after using the actual torus scale fugacities. -/
theorem referenceUV_torusNormalizedShell_scalar_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-h))) (γ : ℝ≥0∞) (q : ℕ) (j : Fin q) :
    let lam := ENNReal.ofReal (C/1000)
    let ζ := referenceUV_sourceFugacity ρ h
    let ν := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
    let N := referenceUV_uvNormScale h * referenceUV_uvJointMass γ ζ ν
    lam*N ≤ 1 →
    referenceUV_uvScalarMass L κ γ ζ h (fun r χ α =>
      referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)) ≤
      (1/32 : ℝ≥0∞)*N + lam*N^2/2 := by
  classical
  intro lam ζ ν N hN
  let τ := referenceUV_uvNormScale h
  let A := referenceUV_fermionFugacity ε h
  let μ := C * (2 : ℝ)^(-h)
  let Nraw := referenceUV_uvJointMass γ ζ ν
  have hη : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ :=
    referenceUV_shellBranchingParameter_eq_scaled C h
  obtain ⟨hA,hr,hs,hl⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have h₀ : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Nraw ≤ 1 := by
    rw [hη, mul_assoc]
    exact hN
  have H := referenceUV_torusScalarShell_summedVariation_le L hL hL₁ M h hh n hM v hv
    κ μ A hκ (by dsimp [μ]; positivity) hA hr hs hl hEdge γ ζ q j h₀
  rw [hη] at H
  unfold referenceUV_uvScalarMass
  refine (mul_le_mul' (a := τ) (b := τ) le_rfl H).trans_eq ?_
  change τ*((1/32 : ℝ≥0∞)*Nraw + (lam*τ)*Nraw^2/2) =
    (1/32 : ℝ≥0∞)*(τ*Nraw) + lam*(τ*Nraw)^2/2
  rw [mul_add, mul_pow, pow_two τ]
  simp only [div_eq_mul_inv]
  congr 1 <;> ac_rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar cutoff-increment comparison in the actual torus scale fugacities. -/
theorem referenceUV_torusNormalizedShell_scalar_difference_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-h))) (γ B : ℝ≥0∞) (q : ℕ) (j : Fin q) :
    let lam := ENNReal.ofReal (C/1000)
    let ζ := referenceUV_sourceFugacity ρ h
    let ν (cut : ℕ) := referenceUV_torusSteinerInputMass L hL v M h cut κ (referenceUV_fermionFugacity ε h)
    let Δ := referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' κ (referenceUV_fermionFugacity ε h)
    let N (cut : ℕ) := referenceUV_uvNormScale h * referenceUV_uvJointMass γ ζ (ν cut)
    let D := referenceUV_uvNormScale h * referenceUV_uvJointMass γ ζ Δ
    lam*B ≤ 1 → N n ≤ B → N n' ≤ B →
    referenceUV_uvScalarMass L κ γ ζ h (fun r χ α =>
      (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)) -
      (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (.inr j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (.inr j))) ≤
      ((1/32 : ℝ≥0∞) + lam*B)*D := by
  classical
  intro lam ζ ν Δ N D hB hn hn'
  let τ := referenceUV_uvNormScale h
  let A := referenceUV_fermionFugacity ε h
  let μ := C * (2 : ℝ)^(-h)
  let Nraw (cut : ℕ) := referenceUV_uvJointMass γ ζ (ν cut)
  let Draw := referenceUV_uvJointMass γ ζ Δ
  let Braw := max (Nraw n) (Nraw n')
  have hBN : τ*Braw ≤ B := by
    unfold Braw
    rcases le_total (Nraw n) (Nraw n') with h | h
    · rw [max_eq_right h]
      exact hn'
    · rw [max_eq_left h]
      exact hn
  have hη : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ :=
    referenceUV_shellBranchingParameter_eq_scaled C h
  obtain ⟨hA,hr,hs,hl⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have h₀ : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Braw ≤ 1 := by
    rw [hη, mul_assoc]
    exact (mul_le_mul' le_rfl hBN).trans hB
  have H := referenceUV_torusScalarShell_difference_summedVariation_le L hL hL₁ M h hh n n' hM hM' v hv
    κ μ A hκ (by dsimp [μ]; positivity) hA hr hs hl hEdge γ ζ Braw q j h₀
    (le_max_left _ _) (le_max_right _ _)
  rw [hη] at H
  unfold referenceUV_uvScalarMass
  refine (mul_le_mul' (a := τ) (b := τ) le_rfl H).trans ?_
  change τ*(((1/32 : ℝ≥0∞) + (lam*τ)*Braw)*Draw) ≤ ((1/32 : ℝ≥0∞) + lam*B)*(τ*Draw)
  calc
    _ = ((1/32 : ℝ≥0∞) + lam*(τ*Braw))*(τ*Draw) := by rw [mul_assoc lam τ Braw]; ac_rfl
    _ ≤ _ := mul_le_mul' (add_le_add le_rfl (mul_le_mul' le_rfl hBN)) le_rfl

end TiltedIsing.Impl.RG
