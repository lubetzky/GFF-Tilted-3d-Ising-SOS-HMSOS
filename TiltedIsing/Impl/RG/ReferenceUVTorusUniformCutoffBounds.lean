-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousScaleBounds
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarScaleBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import Mathlib.Tactic

/-! # Uniform downward induction for the actual torus UV flow -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem irrelevantMass_emptyBand_eq_zero
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ : ℝ) (γ : ℝ≥0∞) :
    referenceUV_uvIrrelevantJointMass γ (referenceUV_sourceFugacity ρ h)
      (referenceUV_torusSteinerInputMass L hL v M h 0 κ (referenceUV_fermionFugacity ε h)) = 0 := by
  classical
  have H (r q f : ℕ) : (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputMass L hL v M h 0 κ (referenceUV_fermionFugacity ε h) r q f
      else 0) = 0 := by
    split_ifs with hi <;> try rfl
    unfold referenceUV_torusSteinerInputMass
    split_ifs with hf <;> try rfl
    have hzero (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
        referenceUV_torusCoefficient (r := r) L hL v χ α M h 0 j = 0 :=
      referenceUV_torusCoefficient_emptyBand_zero_of_irrelevant hf.1 hi.2.1 hi.2.2 L hL v hv χ α M h j
    simp [hzero]
  unfold referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
  simp only [H, mul_zero, tsum_zero]

/-- The downward induction on the actual fixed-cutoff coefficients.
The numerical budget inequalities are uniform in the current scale
and cutoff. Each one is used at its corresponding term of the shell
or coupling-order estimate. -/
theorem referenceUV_torusUniformCutoffBounds_of_budgets
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ ε ρ C C₀ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hpotential : ∀ z, ‖v z‖ ≤ C₀)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (γ K d H E₀ E B₂ B₄ T₂ T₄ T₃ : ℝ≥0∞)
    (hEdge : ∀ (k : ℤ), 0 < k → k ≤ M → ∀ ω,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-k)))
    (hFree : ∀ (k : ℤ) (m : ℕ), 0 ≤ k → k+(m : ℤ) ≤ M → ∀ ω,
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
        ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M k m ω) z‖ₑ) ≤
          E₀*referenceUV_uvNormScale k)
    (hProductEdge : (∫⁻ x, referenceUV_torusProductEdgeWeight L κ x *
      ‖v (referenceUV_toSquareTorus L (-x))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E)
    (hBareSource : ∀ (k : ℤ) (m : ℕ), 0 ≤ k → k+(m : ℤ) ≤ M →
      referenceUV_torusOneSourceOrderMass 0 L hL M k m v κ ≤ B₂)
    (hBareQuartic : ∀ (k : ℤ) (m : ℕ), 0 ≤ k → k+(m : ℤ) ≤ M →
      referenceUV_torusNoSourceOrderMass 1 L hL M k m v κ (0 : Fin 4) ≤ B₄) :
    let lam := ENNReal.ofReal (C/1000)
    let Nmax := K+d
    let a := ENNReal.ofReal C₀
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    let Y := 2*(4*E₀+γ*(576*a*V*H))
    let U := 2*(B₂+γ*1024*a*T₃)
    let R := γ*(1024*a*T₃+128*U*Y)
    lam*Nmax ≤ 1 →
    (5/8 : ℝ≥0∞)*K+2*lam*Nmax^2 ≤ K →
    (1/32 : ℝ≥0∞)*Nmax+lam*Nmax^2/2 ≤ ENNReal.ofReal ρ^4*H →
    γ*128*Y ≤ 1/2 →
    K ≤ ENNReal.ofReal (ρ^2/ε^2)*T₂ →
    K ≤ ENNReal.ofReal (ρ^2/ε^4)*T₄ →
    K ≤ ENNReal.ofReal (ρ^3/ε^2)*T₃ →
    ENNReal.ofReal (ε⁻¹^2)*(γ*(2*a*T₂)) +
      ENNReal.ofReal (ε⁻¹^4)*(γ*B₄+γ*(2*a*T₄+256*E*(2*U*R))) +
      ENNReal.ofReal (ρ*ε⁻¹^2)*(B₂+R) ≤ d →
    ∀ (n : ℕ) (h : ℤ), 0 ≤ h → h+(n : ℤ) ≤ M →
      let mass := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
      let ζ := referenceUV_sourceFugacity ρ h
      let τ := referenceUV_uvNormScale h
      τ*referenceUV_uvIrrelevantJointMass γ ζ mass ≤ K ∧
        τ*referenceUV_uvJointMass γ ζ mass ≤ Nmax := by
  intro lam Nmax a V Y U R hlam hstep hscalar hy h₂ h₄ h₃ hbudget
  let mass (h : ℤ) (n : ℕ) := referenceUV_torusSteinerInputMass L hL v M h n κ
    (referenceUV_fermionFugacity ε h)
  let I (h : ℤ) (n : ℕ) := referenceUV_uvNormScale h *
    referenceUV_uvIrrelevantJointMass γ (referenceUV_sourceFugacity ρ h) (mass h n)
  let N (h : ℤ) (n : ℕ) := referenceUV_uvNormScale h *
    referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h) (mass h n)
  change ∀ (n : ℕ) (h : ℤ), 0 ≤ h → h+(n : ℤ) ≤ M → I h n ≤ K ∧ N h n ≤ Nmax
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h hh hM
    have hI : I h n ≤ K := by
      cases n with
      | zero =>
        unfold I mass
        rw [irrelevantMass_emptyBand_eq_zero L hL M h v hv κ ε ρ γ, mul_zero]
        exact bot_le
      | succ n =>
        have hn : h+1+(n : ℤ) ≤ M := by omega
        obtain ⟨hnextI,hnextN⟩ := ih n (by omega) (h+1) (by omega) hn
        have hN := (mul_le_mul' (le_rfl (a := lam)) hnextN).trans hlam
        have H := referenceUV_torusNormalizedShell_irrelevant_le L hL hL₁ M (h+1)
          (by omega) n hn v hv κ ε ρ C hκ hε hC hsmall (hEdge (h+1) (by omega) (by omega)) γ hN
        rw [show h+1-1 = h by omega, Nat.add_comm 1 n] at H
        exact H.trans ((add_le_add (mul_le_mul' le_rfl hnextI)
          (mul_le_mul' le_rfl (pow_le_pow_left' hnextN 2))).trans hstep)
    have hYsmall : γ*64*Y ≤ 1/2 := by
      have hle : γ*64*Y ≤ γ*128*Y :=
        mul_le_mul' (mul_le_mul' le_rfl (by norm_num)) le_rfl
      exact hle.trans hy
    have hY := referenceUV_torusSmoothedScalarSeries_le_of_jointMassBudget
      L hL hL₁ M h hh n hM v hv hev κ ε ρ C C₀ hκ hε hρ hC hC₀ hpotential hsmall
      γ Nmax H E₀ hEdge (by
        intro k m hk he
        have hm : m < n := by omega
        have hmM : k+(m : ℤ) ≤ M := he.le.trans hM
        exact (ih m hm k (hh.trans hk.le) hmM).2) hlam hscalar
      (hFree h n hh hM) hYsmall
    obtain ⟨H₂,H₄,H₃⟩ := referenceUV_torusImprovedSeries_le_of_scaleBudgets
      L hL M h n hh hM v hv hev C₀ hC₀ hpotential κ ε ρ hκ hε hρ γ B₂ T₂ T₄ T₃ Y E
      (hBareSource h n hh hM) hProductEdge hY hy (hI.trans h₂) (hI.trans h₄) (hI.trans h₃)
    refine ⟨hI, ?_⟩
    have HN := referenceUV_torusJointMass_le_of_dangerousSeries
      L hL M h n hh v hv κ ε ρ hε hρ γ (γ*(2*a*T₂))
      (γ*(2*a*T₄+256*E*(2*U*R))) R B₂ B₄ H₂ H₄ H₃
      (hBareQuartic h n hh hM) (hBareSource h n hh hM)
    exact HN.trans (add_le_add hI hbudget)

end TiltedIsing.Impl.RG
