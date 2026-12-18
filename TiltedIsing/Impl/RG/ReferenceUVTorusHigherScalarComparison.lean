-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import Mathlib.Tactic

/-! # Actual higher-scalar cutoff bounds from the fermion comparison -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- At every source order at least three, the signed scalar cutoff
difference inherits the geometric rate of the full fermion norm. -/
theorem referenceUV_torusHigherScalarDifference_le_of_fermionBounds
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
    (h : ℤ) (n p : ℕ) (hh : 0 ≤ h) (hM : h+((n+p:ℕ):ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64) (γ B B' K : ℝ≥0∞)
    (hLam : ENNReal.ofReal (C/1000)*B ≤ 1)
    (hLam' : (1/32 : ℝ≥0∞)+ENNReal.ofReal (C/1000)*B ≤ 1)
    (hscalar : (1/32 : ℝ≥0∞)*B+ENNReal.ofReal (C/1000)*B^2/2 ≤ K)
    (hB' : B' ≤ (1/2 : ℝ≥0∞)*K)
    (hEdge : ∀ k : ℤ, 0 < k → k ≤ M → ∀ ω,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤ ENNReal.ofReal (C*(2 : ℝ)^(-k)))
    (hAbs : ∀ (k : ℤ) (i : ℕ), 0 ≤ k → k+(i:ℤ) ≤ M →
      referenceUV_uvNormScale k*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
        (referenceUV_torusSteinerInputMass L hL v M k i κ (referenceUV_fermionFugacity ε k)) ≤ B)
    (hΔ : ∀ (k : ℤ) (i : ℕ), 0 ≤ k → k+(i:ℤ) = h+(n:ℤ) →
      referenceUV_torusNormalizedCutoffDifference L hL M k (i+p) i v κ ε ρ γ ≤ B'*(3/4 : ℝ≥0∞)^i)
    {q : ℕ} (hq : 3 ≤ q) (j : Fin q) :
    referenceUV_uvScalarSeries L κ γ (fun r χ α =>
      referenceUV_torusCoefficient (r := r) L hL v χ α M h (n+p) (.inr j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)) ≤
      (ENNReal.ofReal (ρ⁻¹^q)*K)*ENNReal.ofReal ((2 : ℝ)^(-h))*(3/4 : ℝ≥0∞)^n := by
  have htail := referenceUV_torusHigherScalarSeries_le_of_shellBudget L hL M
    (h+(n:ℤ)) (h+((n+p:ℕ):ℤ)) (by omega) v hv κ ρ hρ γ K hq j
    (by
      intro k i hk he
      have hi : k+(i:ℤ) ≤ M := he.le.trans hM
      have hk₀ : 0 < k := by omega
      have H := hAbs k i hk₀.le hi
      have hn := (mul_le_mul' (le_rfl (a := ENNReal.ofReal (C/1000))) H).trans hLam
      have h := referenceUV_torusNormalizedShell_scalar_le L hL hL₁ M k hk₀.le i hi v hv
        κ ε ρ C hκ hε hC hsmall (hEdge k hk₀ (by omega)) γ q j hn
      refine h.trans (le_trans ?_ hscalar)
      simp only [div_eq_mul_inv]
      exact add_le_add (mul_le_mul' le_rfl H)
        (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' H 2)) le_rfl))
    p (h+(n:ℤ)) le_rfl (by omega)
  refine referenceUV_torusHigherScalarDifferenceSeries_le_of_shellBudget L hL M h (h+(n:ℤ))
    hh p v hv κ ρ hρ γ K B' hB' hq j htail ?_ n h le_rfl rfl
  intro k i hk hi
  have hk₀ : 0 < k := hh.trans_lt hk
  have hi' : k+(i:ℤ) ≤ M := by omega
  have hi'' : k+((i+p:ℕ):ℤ) ≤ M := by omega
  have H := referenceUV_torusNormalizedShell_scalar_difference_le L hL hL₁ M k hk₀.le
    (i+p) i hi'' hi' v hv κ ε ρ C hκ hε hC hsmall (hEdge k hk₀ (by omega))
    γ B q j hLam (hAbs k (i+p) hk₀.le hi'') (hAbs k i hk₀.le hi')
  exact H.trans ((mul_le_of_le_one_left' hLam').trans (hΔ k i hk₀.le hi))

end TiltedIsing.Impl.RG
