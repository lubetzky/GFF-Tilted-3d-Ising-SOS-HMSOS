-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScaleParameters
import Mathlib.Tactic

/-! # One-step estimates in the normalized UV norms -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- Sum over the actual joint coefficient orders in the two fugacities. -/
@[expose] noncomputable def referenceUV_uvJointMass (γ ζ : ℝ≥0∞)
    (mass : ℕ → ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' r, ∑' q, ∑' f, γ^r * ζ^q * mass r q f

/-- The irrelevant part of the same joint coefficient sum. -/
@[expose] noncomputable def referenceUV_uvIrrelevantJointMass (γ ζ : ℝ≥0∞)
    (mass : ℕ → ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  referenceUV_uvJointMass γ ζ (fun r q f => if referenceUV_uvIrrelevantPair q f then mass r q f else 0)

set_option backward.isDefEq.respectTransparency false in
/-- The one-step bound for the irrelevant norm, in the actual scale-dependent norm. The constants
in the reserve and the shell edge bound are uniform in the cutoff. -/
theorem referenceUV_torusNormalizedShell_irrelevant_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-h))) (γ : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let mass (k : ℤ) (p : ℕ) := referenceUV_torusSteinerInputMass L hL v M k p κ
      (referenceUV_fermionFugacity ε k)
    let N := referenceUV_uvNormScale h * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ h) (mass h n)
    let NI := referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (mass h n)
    lam*N ≤ 1 →
    referenceUV_uvNormScale (h-1) * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ (h-1)) (mass (h-1) (1+n)) ≤
      (5/8 : ℝ≥0∞)*NI + 2*lam*N^2 := by
  classical
  intro lam mass N NI hN
  let A := referenceUV_fermionFugacity ε h
  let ζ := referenceUV_sourceFugacity ρ h
  let μ := C * (2 : ℝ)^(-h)
  let τ := referenceUV_uvNormScale h
  let Nraw := referenceUV_uvJointMass γ ζ (mass h n)
  let NIraw := referenceUV_uvIrrelevantJointMass γ ζ (mass h n)
  let Out := referenceUV_uvIrrelevantJointMass γ (ζ/2)
    (referenceUV_torusSteinerInputMass L hL v M (h-1) (1+n) κ (A/Real.sqrt 2))
  have hlam : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ :=
    referenceUV_shellBranchingParameter_eq_scaled C h
  obtain ⟨hA,hr,hs,hl⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have hraw : 4*Out ≤ (5/8 : ℝ≥0∞)*NIraw + 2*(lam*τ)*Nraw^2 := by
    have h₀ : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Nraw ≤ 1 := by
      rw [hlam, mul_assoc]
      exact hN
    have H := referenceUV_torusCanonicalIrrelevantShell_summedNorm_le L hL hL₁
      M h hh n hM v hv κ μ A hκ (by dsimp [μ]; positivity) hA hr hs hl hEdge γ ζ h₀
    rw [hlam] at H
    have hO : (∑' r, ∑' q, γ^r * (ζ/2)^q * ∑' f, (if referenceUV_uvIrrelevantPair q f then
        referenceUV_torusSteinerInputMass L hL v M (h-1) (1+n) κ (A/Real.sqrt 2) r q f else 0)) = Out := by
      unfold Out referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
      simp_rw [ENNReal.tsum_mul_left]
    rw [hO] at H
    exact H
  change referenceUV_uvNormScale (h-1) * referenceUV_uvIrrelevantJointMass γ
    (referenceUV_sourceFugacity ρ (h-1)) (referenceUV_torusSteinerInputMass L hL v M
      (h-1) (1+n) κ (referenceUV_fermionFugacity ε (h-1))) ≤ _
  rw [referenceUV_uvNormScale_pred, referenceUV_sourceFugacity_pred, referenceUV_fermionFugacity_pred]
  change (4*τ)*Out ≤ (5/8 : ℝ≥0∞)*(τ*NIraw) + 2*lam*(τ*Nraw)^2
  calc
    _ = τ*(4*Out) := by ac_rfl
    _ ≤ τ*((5/8 : ℝ≥0∞)*NIraw + 2*(lam*τ)*Nraw^2) := mul_le_mul' le_rfl hraw
    _ = _ := by rw [mul_add, mul_pow, pow_two τ]; ac_rfl

set_option backward.isDefEq.respectTransparency false in
/-- The one-step difference bound in the actual scale-dependent norm. -/
theorem referenceUV_torusNormalizedShell_difference_irrelevant_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-h))) (γ B : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let mass (k : ℤ) (p : ℕ) := referenceUV_torusSteinerInputMass L hL v M k p κ
      (referenceUV_fermionFugacity ε k)
    let diff (k : ℤ) (p p' : ℕ) := referenceUV_torusSteinerInputDifferenceMass L hL v M k p p' κ
      (referenceUV_fermionFugacity ε k)
    let N (p : ℕ) := referenceUV_uvNormScale h * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ h) (mass h p)
    let D := referenceUV_uvNormScale h * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ h) (diff h n n')
    let DI := referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (diff h n n')
    lam*B ≤ 1 → N n ≤ B → N n' ≤ B →
    referenceUV_uvNormScale (h-1) * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ (h-1)) (diff (h-1) (1+n) (1+n')) ≤
      (5/8 : ℝ≥0∞)*DI + 4*lam*B*D := by
  classical
  intro lam mass diff N D DI hB hn hn'
  let A := referenceUV_fermionFugacity ε h
  let ζ := referenceUV_sourceFugacity ρ h
  let μ := C * (2 : ℝ)^(-h)
  let τ := referenceUV_uvNormScale h
  let Nraw (cut : ℕ) := referenceUV_uvJointMass γ ζ (mass h cut)
  let Draw := referenceUV_uvJointMass γ ζ (diff h n n')
  let DIraw := referenceUV_uvIrrelevantJointMass γ ζ (diff h n n')
  let Braw := max (Nraw n) (Nraw n')
  let Out := referenceUV_uvIrrelevantJointMass γ (ζ/2)
    (referenceUV_torusSteinerInputDifferenceMass L hL v M (h-1) (1+n) (1+n') κ (A/Real.sqrt 2))
  have hBN : τ*Braw ≤ B := by
    unfold Braw
    rcases le_total (Nraw n) (Nraw n') with h | h
    · rw [max_eq_right h]
      exact hn'
    · rw [max_eq_left h]
      exact hn
  have hlam : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ :=
    referenceUV_shellBranchingParameter_eq_scaled C h
  obtain ⟨hA,hr,hs,hl⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have hraw : 4*Out ≤ (5/8 : ℝ≥0∞)*DIraw + 4*(lam*τ)*Braw*Draw := by
    have h₀ : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Braw ≤ 1 := by
      rw [hlam, mul_assoc]
      exact (mul_le_mul' le_rfl hBN).trans hB
    have H := referenceUV_torusCanonicalIrrelevantShell_difference_summedNorm_le L hL hL₁
      M h hh n n' hM hM' v hv κ μ A hκ (by dsimp [μ]; positivity) hA hr hs hl hEdge γ ζ Braw h₀
      (le_max_left _ _) (le_max_right _ _)
    rw [hlam] at H
    have hO : (∑' r, ∑' q, γ^r * (ζ/2)^q * ∑' f, (if referenceUV_uvIrrelevantPair q f then
        referenceUV_torusSteinerInputDifferenceMass L hL v M (h-1) (1+n) (1+n') κ (A/Real.sqrt 2) r q f else 0)) = Out := by
      unfold Out referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
      simp_rw [ENNReal.tsum_mul_left]
    rw [hO] at H
    exact H
  change referenceUV_uvNormScale (h-1) * referenceUV_uvIrrelevantJointMass γ
    (referenceUV_sourceFugacity ρ (h-1)) (referenceUV_torusSteinerInputDifferenceMass L hL v M
      (h-1) (1+n) (1+n') κ (referenceUV_fermionFugacity ε (h-1))) ≤ _
  rw [referenceUV_uvNormScale_pred, referenceUV_sourceFugacity_pred, referenceUV_fermionFugacity_pred]
  change (4*τ)*Out ≤ (5/8 : ℝ≥0∞)*(τ*DIraw) + 4*lam*B*(τ*Draw)
  calc
    _ = τ*(4*Out) := by ac_rfl
    _ ≤ τ*((5/8 : ℝ≥0∞)*DIraw + 4*(lam*τ)*Braw*Draw) := mul_le_mul' le_rfl hraw
    _ = (5/8 : ℝ≥0∞)*(τ*DIraw) + 4*lam*(τ*Braw)*(τ*Draw) := by rw [mul_add]; ac_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hBN) le_rfl)

end TiltedIsing.Impl.RG
