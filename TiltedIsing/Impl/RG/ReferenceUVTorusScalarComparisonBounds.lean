-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
import Mathlib.Tactic

/-! # Scalar comparison from the common fermionic UV bounds -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The shell estimate and the normalized fermionic rate yield both
scalar bounds at the matching scale, for every source order at least
three. The same constants work for the four-source trace input. -/
theorem referenceUV_torusHigherScalarBounds_of_uniformComparison
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M n : ℕ) (hn : n ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64) (γ B : ℝ≥0∞)
    (hlam : ENNReal.ofReal (C/1000)*B ≤ 1/16)
    (hEdge : ∀ (k : ℤ), 0 < k → k ≤ M → ∀ c,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k c κ x ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-k)))
    (hAbs : ∀ (k : ℤ) (i : ℕ), 0 ≤ k → k+(i:ℤ) ≤ M →
      referenceUV_uvNormScale k*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
        (referenceUV_torusSteinerInputMass L hL v M k i κ (referenceUV_fermionFugacity ε k)) ≤ B)
    (hΔ : ∀ (k : ℤ) (i p : ℕ), 0 ≤ k → k+((i+p:ℕ):ℤ) ≤ M →
      referenceUV_torusNormalizedCutoffDifference L hL M k (i+p) i v κ ε ρ γ ≤
        (2*B)*(3/4 : ℝ≥0∞)^i)
    {q : ℕ} (hq : 3 ≤ q) (j : Fin q) :
    let W (n r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
      referenceUV_torusCoefficient (r := r) L hL v χ α M 0 n (.inr j)
    let D := ENNReal.ofReal (ρ⁻¹^q)*(4*B)
    referenceUV_uvScalarSeries L κ γ (W n) ≤ D ∧
      (∀ p : ℕ, n+p ≤ M →
        referenceUV_uvScalarSeries L κ γ (fun r χ α => W (n+p) r χ α-W n r χ α) ≤
          D*(3/4 : ℝ≥0∞)^n) := by
  intro W D
  let lam := ENNReal.ofReal (C/1000)
  have hl₀ : lam*B ≤ 1 := hlam.trans (by norm_num)
  have hc₁ : (1/32 : ℝ≥0∞)+(1/16) ≤ 1 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div]
  have hl₁ : (1/32 : ℝ≥0∞)+lam*B ≤ 1 := (add_le_add_right hlam _).trans hc₁
  have hl₂ : (1/32 : ℝ≥0∞)*B+lam*B^2/2 ≤ 4*B := by
    have hb : lam*B^2/2 ≤ B := by
      rw [pow_two, ← mul_assoc, div_eq_mul_inv, mul_assoc]
      exact (mul_le_of_le_one_left' hl₀).trans (mul_le_of_le_one_right' (by norm_num))
    calc
      _ ≤ B+B := add_le_add (mul_le_of_le_one_left' (by norm_num)) hb
      _ = 2*B := (two_mul _).symm
      _ ≤ 4*B := mul_le_mul' (by norm_num) le_rfl
  have hc₃ : (1/2 : ℝ≥0∞)*4 = 2 := by
    rw [div_eq_mul_inv, one_mul, show (4 : ℝ≥0∞) = 2*2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hB' : (2 : ℝ≥0∞)*B ≤ (1/2 : ℝ≥0∞)*(4*B) := by rw [← mul_assoc, hc₃]
  constructor
  · have H := referenceUV_torusHigherScalarSeries_le_of_shellBudget L hL M 0 (n:ℤ)
      (by norm_num) v hv κ ρ hρ γ (4*B) hq j
      (by
        intro k m hk hm
        have hm' : k+(m:ℤ) ≤ M := by omega
        have hN := hAbs k m hk.le hm'
        have hN' : lam*(referenceUV_uvNormScale k*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
            (referenceUV_torusSteinerInputMass L hL v M k m κ (referenceUV_fermionFugacity ε k))) ≤ 1 :=
          (mul_le_mul' le_rfl hN).trans hl₀
        have H := referenceUV_torusNormalizedShell_scalar_le L hL hL₁ M k hk.le m hm' v hv κ ε ρ C
          hκ hε hC hsmall (hEdge k hk (by omega)) γ q j hN'
        refine H.trans (le_trans ?_ hl₂)
        simp only [div_eq_mul_inv]
        exact add_le_add (mul_le_mul' le_rfl hN)
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hN 2)) le_rfl))
      n 0 le_rfl (by simp)
    simpa [W, D] using H
  · intro p hp
    have H := referenceUV_torusHigherScalarDifference_le_of_fermionBounds L hL hL₁ M 0 n p
      (by norm_num) (by simpa using (show ((n+p:ℕ):ℤ) ≤ M by exact_mod_cast hp))
      v hv κ ε ρ C hκ hε hρ hC hsmall γ B (2*B) (4*B) hl₀ hl₁ hl₂ hB' hEdge hAbs
      (fun k i hk hi => hΔ k i p hk (by omega)) hq j
    simpa [W, D] using H

end TiltedIsing.Impl.RG
