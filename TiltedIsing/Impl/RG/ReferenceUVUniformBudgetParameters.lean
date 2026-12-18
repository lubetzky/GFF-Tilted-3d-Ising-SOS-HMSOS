-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Choosing the uniform scale and coupling reserves -/

public section

open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Source fugacity chosen using the shell constant and the bare source. -/
@[expose] noncomputable def referenceUV_sourceRadius (ε lam B₂ : ℝ) : ℝ :=
  (1024*(1+lam)*(1+(1+ε⁻¹^2*B₂)))⁻¹

/-- The norm reserves can be fixed before the coupling radius. The
radius depends on the bubble, trace, bare-source, and potential budgets,
with no dependence on the cutoff, scale, or source order. -/
theorem referenceUV_uniformBudgetParameters
    (ε lam a V E₀ E B₂ B₄ : ℝ)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hV : 0 ≤ V) (hE₀ : 0 ≤ E₀)
    (hE : 0 ≤ E) (hB₂ : 0 ≤ B₂) (hB₄ : 0 ≤ B₄) :
    let ρ := referenceUV_sourceRadius ε lam B₂
    0 < ρ ∧ ∃ K ≥ 0, ∃ d > 0, ∃ H ≥ 0, ∃ T₂ ≥ 0, ∃ T₄ ≥ 0, ∃ T₃ ≥ 0, ∃ γ₀ > 0,
      let N := K+d
      lam*N ≤ 1/64 ∧ (5/8)*K+2*lam*N^2 ≤ K ∧ (1/32)*N+lam*N^2/2 ≤ ρ^4*H ∧
      K ≤ (ρ^2/ε^2)*T₂ ∧ K ≤ (ρ^2/ε^4)*T₄ ∧ K ≤ (ρ^3/ε^2)*T₃ ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
        let Y := 2*(4*E₀+γ*(576*a*V*H))
        let U := 2*(B₂+γ*1024*a*T₃)
        let R := γ*(1024*a*T₃+128*U*Y)
        γ*128*Y ≤ 1/2 ∧
        ε⁻¹^2*(γ*(2*a*T₂)) + ε⁻¹^4*(γ*B₄+γ*(2*a*T₄+256*E*(2*U*R))) +
          (ρ*ε⁻¹^2)*(B₂+R) ≤ d := by
  let b := 1+ε⁻¹^2*B₂
  have hb : 0 < b := by dsimp [b]; positivity
  let ρ := referenceUV_sourceRadius ε lam B₂
  have hρ : 0 < ρ := by unfold ρ referenceUV_sourceRadius; positivity
  let d := 2*b*ρ
  have hd : 0 < d := by unfold d; positivity
  have hstrong : 128*lam*d ≤ 1 := by
    have hden : 0 < 1024*(1+lam)*(1+b) := by positivity
    unfold d ρ referenceUV_sourceRadius
    change 128*lam*(2*b*(1024*(1+lam)*(1+b))⁻¹) ≤ 1
    rw [← mul_assoc (128*lam) (2*b), ← div_eq_mul_inv, div_le_one hden]
    nlinarith [mul_nonneg hlam hb.le]
  have hsmall : 32*lam*d ≤ 1 := by nlinarith only [hstrong]
  let K := 32*lam*d^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hk : K ≤ d := by
    have H := mul_le_mul_of_nonneg_right hsmall hd.le
    unfold K
    nlinarith only [H]
  let N := K+d
  have hn : 0 ≤ N := by unfold N; positivity
  have hN : N ≤ 2*d := by unfold N; linarith
  let H := d/ρ^4
  let T₂ := K/(ρ^2/ε^2)
  let T₄ := K/(ρ^2/ε^4)
  let T₃ := K/(ρ^3/ε^2)
  have hH : 0 ≤ H := by unfold H; positivity
  have ht₂ : 0 ≤ T₂ := by unfold T₂; positivity
  have ht₄ : 0 ≤ T₄ := by unfold T₄; positivity
  have ht₃ : 0 ≤ T₃ := by unfold T₃; positivity
  let Y (γ : ℝ) := 2*(4*E₀+γ*(576*a*V*H))
  let U (γ : ℝ) := 2*(B₂+γ*1024*a*T₃)
  let R (γ : ℝ) := γ*(1024*a*T₃+128*U γ*Y γ)
  let F (γ : ℝ) := γ*128*Y γ
  let G (γ : ℝ) := ε⁻¹^2*(γ*(2*a*T₂)) +
    ε⁻¹^4*(γ*B₄+γ*(2*a*T₄+256*E*(2*U γ*R γ))) + (ρ*ε⁻¹^2)*(B₂+R γ)
  have hF : Continuous F := by unfold F Y; fun_prop
  have hG : Continuous G := by unfold G R U Y; fun_prop
  have hF₀ : F 0 < 1/2 := by norm_num [F]
  have hG₀ : G 0 < d := by
    simp only [G, R, zero_mul, mul_zero, zero_add, add_zero]
    unfold d b
    nlinarith only [mul_pos hρ (by norm_num : (0 : ℝ) < 1),
      mul_nonneg (sq_nonneg ε⁻¹) hB₂, mul_nonneg hρ.le (mul_nonneg (sq_nonneg ε⁻¹) hB₂)]
  have hev : ∀ᶠ γ : ℝ in 𝓝 0, F γ < 1/2 ∧ G γ < d :=
    (hF.continuousAt.eventually_lt continuousAt_const hF₀).and
      (hG.continuousAt.eventually_lt continuousAt_const hG₀)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨hρ,K,hK,d,hd,H,hH,T₂,ht₂,T₄,ht₄,T₃,ht₃,s/2,by positivity,?_⟩
  change lam*N ≤ 1/64 ∧ (5/8)*K+2*lam*N^2 ≤ K ∧ (1/32)*N+lam*N^2/2 ≤ ρ^4*H ∧
    K ≤ (ρ^2/ε^2)*T₂ ∧ K ≤ (ρ^2/ε^4)*T₄ ∧ K ≤ (ρ^3/ε^2)*T₃ ∧ _
  have hN2 : N^2 ≤ (2*d)^2 := pow_le_pow_left₀ hn hN 2
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hN hlam, hstrong]
  · nlinarith only [mul_le_mul_of_nonneg_left hN2 hlam, show K = 32*lam*d^2 from rfl, hK]
  · have hH' : ρ^4*H = d := by unfold H; field_simp
    rw [hH']
    nlinarith only [hN, mul_le_mul_of_nonneg_left hN2 hlam,
      mul_le_mul_of_nonneg_right hsmall hd.le, hd.le]
  · unfold T₂
    exact (mul_div_cancel₀ _ (by positivity : ρ^2/ε^2 ≠ 0)).ge
  · unfold T₄
    exact (mul_div_cancel₀ _ (by positivity : ρ^2/ε^4 ≠ 0)).ge
  · unfold T₃
    exact (mul_div_cancel₀ _ (by positivity : ρ^3/ε^2 ≠ 0)).ge
  · intro γ hγ hγs
    have hdist : dist γ 0 < s := by rw [Real.dist_0_eq_abs, abs_of_nonneg hγ]; linarith
    exact ⟨(hball hdist).1.le, (hball hdist).2.le⟩

end TiltedIsing.Impl.RG
