-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareCouplingAnalytic
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import Mathlib.Tactic

/-! # Bare-coupling analyticity and locally uniform higher-source limits -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG

/-- The fixed spatial weight dominates the unweighted variation
on the full chart, including all collision positions. -/
theorem referenceUV_torusSteinerWeight_one_le {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    1 ≤ referenceUV_torusSteinerWeight L κ x := by
  classical
  let W := Finset.univ.image (fun i => referenceUV_toSquareTorus L (x i))
  have hW : W.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (referenceUV_steinerWeight κ W)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  have hpoly : (1 : ℝ) ≤ (1+Metric.diam (W : Set (ReferenceUVSquareTorus L)))^2 := by
    nlinarith [Metric.diam_nonneg (s := (W : Set (ReferenceUVSquareTorus L))),
      sq_nonneg (Metric.diam (W : Set (ReferenceUVSquareTorus L)))]
  have he : (1 : ℝ) ≤ Real.exp (2*κ*referenceUV_steinerLength W) :=
    Real.one_le_exp (by
      exact mul_nonneg (by positivity) (referenceUV_steinerLength_nonneg W hW))
  exact one_le_mul_of_one_le_of_one_le hpoly he

private theorem scalarSeries_single_totalVariation_le {q : ℕ}
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ) (γ : ℝ≥0∞)
    (W : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ)
    (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) (j : Fin q) :
    γ^r*(W r χ α).variation Set.univ ≤ referenceUV_uvScalarSeries L κ γ W := by
  letI : Nonempty (Fin 0 ⊕ Fin q) := ⟨.inr j⟩
  let F (c : Fin q → Bool) (a : Fin 0 → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r c a).variation
  have h₀ : (W r χ α).variation Set.univ ≤ F χ α := by
    change (W r χ α).variation Set.univ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r χ α).variation
    rw [← lintegral_one]
    exact lintegral_mono (referenceUV_torusSteinerWeight_one_le L κ hκ)
  have h₁ : F χ α ≤ ∑ c, ∑ a, F c a :=
    (Finset.single_le_sum (f := F χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ a, F c a) (fun _ _ => zero_le) (Finset.mem_univ χ))
  exact (mul_le_mul' le_rfl (h₀.trans h₁)).trans (ENNReal.le_tsum
    (f := fun k => γ^k*∑ c, ∑ a, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(W k c a).variation) r)

/-- For every fixed source order at least three, the actual pinned
reference coefficient is analytic in the bare coupling on the
comparison disc. Its finite-cutoff pairings converge locally
uniformly there. Coefficient tests may include collision mass. -/
theorem referenceUV_torusHigherSourcePairing_analyticCutoffLimit
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (R : ℝ≥0) (hR : 0 < R) (B B' K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hLam : ENNReal.ofReal (C/1000)*B ≤ 1)
    (hLam' : (1/32 : ℝ≥0∞)+ENNReal.ofReal (C/1000)*B ≤ 1)
    (hscalar : (1/32 : ℝ≥0∞)*B+ENNReal.ofReal (C/1000)*B^2/2 ≤ K)
    (hB' : B' ≤ (1/2 : ℝ≥0∞)*K)
    (hEdge : ∀ (M : ℕ) (k : ℤ), 0 < k → k ≤ M → ∀ ω,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤ ENNReal.ofReal (C*(2 : ℝ)^(-k)))
    (hAbs : ∀ (M : ℕ) (k : ℤ) (i : ℕ), 0 ≤ k → k+(i:ℤ) ≤ M →
      referenceUV_uvNormScale k*referenceUV_uvJointMass (R : ℝ≥0∞) (referenceUV_sourceFugacity ρ k)
        (referenceUV_torusSteinerInputMass L hL v M k i κ (referenceUV_fermionFugacity ε k)) ≤ B)
    (hΔ : ∀ (M : ℕ) (k : ℤ) (i p : ℕ), 0 ≤ k → k+((i+p:ℕ):ℤ) ≤ M →
      referenceUV_torusNormalizedCutoffDifference L hL M k (i+p) i v κ ε ρ (R : ℝ≥0∞) ≤
        B'*(3/4 : ℝ≥0∞)^i)
    {q : ℕ} (hq : 3 ≤ q) (χ : Fin q → Bool) (j : Fin q)
    (ψ : ((Fin 0 ⊕ Fin q) → ℝ × ℝ) → ℝ) (hψm : Measurable ψ) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ b : ℕ → ℂ,
      let U := Metric.ball (0 : ℂ) R
      let μ (N r : ℕ) := referenceUV_torusCoefficient (r := r) L hL v χ
        (Fin.elim0 : Fin 0 → Bool × Bool) N 0 N (.inr j)
      let c (N r : ℕ) := ∫ᵛ z, ψ z ∂•(μ N r)
      let F (N : ℕ) (g : ℂ) := ∑' r, c N r*g^r
      let Ulim (g : ℂ) := ∑' r, b r*g^r
      (∀ r, Tendsto (fun N => c N r) atTop (𝓝 (b r))) ∧
      (∀ N, AnalyticOnNhd ℂ (F N) U) ∧
        AnalyticOnNhd ℂ Ulim U ∧ TendstoLocallyUniformlyOn F Ulim atTop U := by
  let γ := (R : ℝ≥0∞)
  let A := ENNReal.ofReal (ρ⁻¹^q)*K
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let μ (N r : ℕ) := referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N (.inr j)
  let W (M n r : ℕ) (c : Fin q → Bool) (a : Fin 0 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v c a M 0 n (.inr j)
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
  have hbase (N r : ℕ) : γ^r*(μ N r).variation Set.univ ≤ A := by
    have H := referenceUV_torusHigherScalarSeries_le_of_shellBudget L hL N 0 (N:ℤ) (by norm_num)
      v hv κ ρ hρ γ K hq j
      (by
        intro k i hk hi
        have hn := hAbs N k i hk.le hi.le
        have hl := (mul_le_mul' (le_rfl (a := ENNReal.ofReal (C/1000))) hn).trans hLam
        have H := referenceUV_torusNormalizedShell_scalar_le L hL hL₁ N k hk.le i hi.le v hv
          κ ε ρ C hκ hε hC hsmall (hEdge N k hk (by omega)) γ q j hl
        refine H.trans (le_trans ?_ hscalar)
        simp only [div_eq_mul_inv]
        exact add_le_add (mul_le_mul' le_rfl hn) (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hn 2)) le_rfl))
      N 0 le_rfl (by simp)
    have H' : referenceUV_uvScalarSeries L κ γ (W N N) ≤ A := by simpa [A, W] using H
    exact (scalarSeries_single_totalVariation_le L κ hκ γ (W N N) r χ α j).trans H'
  have hdiff (N N' r : ℕ) (hNN' : N ≤ N') :
      γ^r*(μ N' r-μ N r).variation Set.univ ≤ A*(3/4 : ℝ≥0∞)^N := by
    let p := N'-N
    have he : N+p = N' := Nat.add_sub_of_le hNN'
    have hcommon : μ N r = W N' N r χ α :=
      referenceUV_torusCoefficient_eq_of_ambient (r := r) L hL v χ α N N' 0 N
        (by simp) (by simpa using (show (N:ℤ) ≤ N' by exact_mod_cast hNN')) (.inr j)
    have H := referenceUV_torusHigherScalarDifference_le_of_fermionBounds L hL hL₁ N' 0 N p (by norm_num)
      (by simp [he]) v hv κ ε ρ C hκ hε hρ hC hsmall γ B B' K hLam hLam' hscalar hB'
      (hEdge N') (hAbs N')
      (fun k i hk hi => hΔ N' k i p hk (by omega)) hq j
    have H' : referenceUV_uvScalarSeries L κ γ (fun k c a => W N' N' k c a-W N' N k c a) ≤
        A*(3/4 : ℝ≥0∞)^N := by simpa [A,W,he] using H
    rw [hcommon]
    exact (scalarSeries_single_totalVariation_le L κ hκ γ
      (fun k c a => W N' N' k c a-W N' N k c a) r χ α j).trans H'
  apply referenceUV_torusPairing_analyticCutoffLimit_of_pairwiseVariation L hL v χ α 0 id
    (.inr j) ψ hψm hψ R hR A.toReal (3/4) (by norm_num) (by norm_num)
  · intro N r
    have h := ENNReal.toReal_mono hAt (hbase N r)
    simpa [μ, γ, ENNReal.toReal_mul, ENNReal.toReal_pow, Measure.real, mul_comm] using h
  · intro N N' r hNN'
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt (by finiteness)) (hdiff N N' r hNN')
    simpa [μ, γ, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, Measure.real, mul_comm] using h

end TiltedIsing.Impl.RG
