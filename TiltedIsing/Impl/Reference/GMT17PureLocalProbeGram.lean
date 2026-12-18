-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
public import TiltedIsing.Impl.RG.CorrectGramMomentum
public import TiltedIsing.Impl.RG.CorrectGramNode
import Mathlib.Tactic

/-!
# Gram vectors of the probe covariance in the RG Gram space

Ingredient (d') of the cluster bound (sub-step (3) of the construction lemma ) at
`J = 0`. The Gram–Hadamard bound of the residual BBF determinant (GMT17 §6.1, arXiv:1406.7710;
BM04 §2, arXiv:cond-mat/0303319; A. Abdesselam, V. Rivasseau, arXiv:hep-th/9409094) is formulated
in the project's tree machinery on the fixed Hilbert space `RG.CorrectGramSpace`
(two copies of `L²` of the normalized momentum square). This file realizes the probe covariance
`probeCovariance c0 L N` there, with norms bounded uniformly in the volume.

## Statement

* `inner_momentumCharacter` (PROVEN): the characters `k ↦ e^{i k·n}`, `n ∈ ℤ²`, are orthonormal in
 `L²(dk/(2π)²)` on the momentum square (from `RG.normalizedFourierInverse_one`).
* `probeGramU`, `probeGramV`: for a probe site `p = (j, ω)`, the vectors
 `Σ_n L^{-1} √|s_ω(p_n)| e^{i p_n·x_j} e_n` and `Σ_n L^{-1} sgn(s_ω(p_n)) √|s_ω(p_n)| e^{i p_n·x_j} e_n`
 (`s_ω = f_0/D̄_ω`, `e_n` the characters) in the `ω`-component of `CorrectGramSpace`.
* `probeCovariance_eq_inner` (PROVEN): `probeCovariance c0 L N p p' = ⟪U p, V p'⟫` for `L ≠ 0`, `N > 0`.
* `norm_probeGramU_sq_le`, `norm_probeGramV_sq_le` (PROVEN): for `c₀ > 0`, `L ≥ 1`,
 `‖U p‖², ‖V p‖² ≤ (c₀/π + 5)² · 4/(√Δ c₀)`, independent of `L` and `N`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG MeasureTheory

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The character `k ↦ e^{i k·n}` in `L²` of the normalized momentum square. -/
noncomputable def momentumCharacter (n : ℤ × ℤ) : Lp ℂ 2 fatPatternMomentumMeasure :=
  (correctGramCharacter_memLp n).toLp (correctGramCharacter n)

theorem inner_momentumCharacter (n n' : ℤ × ℤ) :
    ⟪momentumCharacter n, momentumCharacter n'⟫_ℂ = if n = n' then 1 else 0 := by
  have h := normalizedFourierInverse_one (n' - n)
  rw [normalizedFourierInverse_eq_momentumIntegral] at h
  have hite : (if n = n' then (1 : ℂ) else 0) = if n' - n = (0, 0) then 1 else 0 := by
    by_cases hn : n = n'
    · subst hn; simp only [if_true, sub_self]; rfl
    · have : n' - n ≠ (0, 0) := fun h0 => hn (sub_eq_zero.mp h0).symm
      rw [if_neg hn, if_neg this]
  rw [hite, ← h, momentumCharacter, momentumCharacter, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(correctGramCharacter_memLp n).coeFn_toLp,
    (correctGramCharacter_memLp n').coeFn_toLp] with k h1 h2
  rw [h1, h2, RCLike.inner_apply']
  simp only [correctGramCharacter, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, one_mul, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem orthonormal_momentumCharacter : Orthonormal ℂ momentumCharacter := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_momentumCharacter]

/-- `z ↦ z/√|z|` (zero at zero): `√|z| · sqrtPhase z = z`. -/
noncomputable def sqrtPhase (z : ℂ) : ℂ := if z = 0 then 0 else z / (Real.sqrt ‖z‖ : ℂ)

theorem sqrt_mul_sqrtPhase (z : ℂ) : (Real.sqrt ‖z‖ : ℂ) * sqrtPhase z = z := by
  unfold sqrtPhase
  split_ifs with h
  · simp [h]
  · have : (Real.sqrt ‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne'
    field_simp

theorem norm_sqrtPhase (z : ℂ) : ‖sqrtPhase z‖ = Real.sqrt ‖z‖ := by
  unfold sqrtPhase
  split_ifs with h
  · simp [h]
  · have hs : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have := Real.sq_sqrt (norm_nonneg z)
    field_simp
    nlinarith

theorem norm_samplePhase (N : ℕ) (n : ℤ × ℤ) (j : Fin N × Fin N) : ‖samplePhase N n j‖ = 1 := by
  have : samplePhase N n j = Complex.exp (Complex.I *
      ((2 * Real.pi * (((n.1 : ℝ) + 1 / 2) * ((j.1 : ℕ) : ℝ) +
        ((n.2 : ℝ) + 1 / 2) * ((j.2 : ℕ) : ℝ)) / N : ℝ) : ℂ)) := by
    rw [samplePhase]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal]

/-- Embedding into the `ω` component of `CorrectGramSpace`. -/
noncomputable def chirEmbed (w : ℤˣ) (f : Lp ℂ 2 fatPatternMomentumMeasure) : CorrectGramSpace :=
  if w = 1 then WithLp.toLp 2 (f, 0) else WithLp.toLp 2 (0, f)

theorem inner_chirEmbed (w w' : ℤˣ) (f g : Lp ℂ 2 fatPatternMomentumMeasure) :
    ⟪chirEmbed w f, chirEmbed w' g⟫_ℂ = if w = w' then ⟪f, g⟫_ℂ else 0 := by
  rcases Int.units_eq_one_or w with rfl | rfl <;> rcases Int.units_eq_one_or w' with rfl | rfl <;>
    simp [chirEmbed, WithLp.prod_inner_apply]

theorem norm_chirEmbed (w : ℤˣ) (f : Lp ℂ 2 fatPatternMomentumMeasure) :
    ‖chirEmbed w f‖ = ‖f‖ := by
  have h : ‖chirEmbed w f‖ ^ 2 = ‖f‖ ^ 2 := by
    unfold chirEmbed
    split_ifs <;> simp
  rw [← Real.sqrt_sq (norm_nonneg (chirEmbed w f)), h, Real.sqrt_sq (norm_nonneg f)]

/-- The first-shell multiplier `s_ω(p_n)` at the mode `n`. -/
noncomputable def probeSymbol (L : ℝ) (w : ℤˣ) (n : ℤ × ℤ) : ℂ :=
  P.shellMultiplier c0 0 0 w (adaptedMode L n)

/-- The left Gram vector of the probe `p = (j, ω)`. -/
noncomputable def probeGramU (L : ℝ) (N : ℕ) (p : Fin (probeDim N)) : CorrectGramSpace :=
  chirEmbed ((probeEquiv N).symm p).2 (∑ n ∈ irModes c0 L,
    ((((L⁻¹ * Real.sqrt ‖P.probeSymbol c0 L ((probeEquiv N).symm p).2 n‖ : ℝ) : ℂ) *
      conj ((samplePhase N n ((probeEquiv N).symm p).1)⁻¹)) • momentumCharacter n))

/-- The right Gram vector of the probe `p' = (j', ω')`. -/
noncomputable def probeGramV (L : ℝ) (N : ℕ) (p : Fin (probeDim N)) : CorrectGramSpace :=
  chirEmbed ((probeEquiv N).symm p).2 (∑ n ∈ irModes c0 L,
    (((L⁻¹ : ℝ) : ℂ) * sqrtPhase (P.probeSymbol c0 L ((probeEquiv N).symm p).2 n) *
      samplePhase N n ((probeEquiv N).symm p).1) • momentumCharacter n)

/-- **Gram representation of the probe covariance** (PROVEN). -/
theorem probeCovariance_eq_inner {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (p p' : Fin (probeDim N)) :
    P.probeCovariance c0 L N p p' = ⟪P.probeGramU c0 L N p, P.probeGramV c0 L N p'⟫_ℂ := by
  rw [probeGramU, probeGramV, inner_chirEmbed, orthonormal_momentumCharacter.inner_sum,
    probeCovariance]
  split_ifs with hω
  · rw [positionPropagator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← samplePhase_div L hL N hN n, ← hω]
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    simp only [probeSymbol, map_mul, Complex.conj_ofReal, RCLike.conj_conj]
    have hs := sqrt_mul_sqrtPhase (P.shellMultiplier c0 0 0 ((probeEquiv N).symm p).2 (adaptedMode L n))
    push_cast
    linear_combination (-(L : ℂ)⁻¹ * (L : ℂ)⁻¹ * (samplePhase N n ((probeEquiv N).symm p).1)⁻¹ *
      samplePhase N n ((probeEquiv N).symm p').1) * hs
  · rfl

theorem norm_probeGram_sq_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) (w : ℤˣ)
    (a : ℤ × ℤ → ℂ) (ha : ∀ n, ‖a n‖ = L⁻¹ * Real.sqrt ‖P.probeSymbol c0 L w n‖) :
    ‖chirEmbed w (∑ n ∈ irModes c0 L, a n • momentumCharacter n)‖ ^ 2 ≤
      (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0)) := by
  have hLpos : 0 < L := by linarith
  rw [norm_chirEmbed, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    orthonormal_momentumCharacter.inner_sum, RCLike.re_to_complex]
  have hterm : ∀ n, (conj (a n) * a n).re = L⁻¹ ^ 2 * ‖P.probeSymbol c0 L w n‖ := by
    intro n
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha, mul_pow,
      Real.sq_sqrt (norm_nonneg _)]
    norm_cast
  rw [Complex.re_sum]
  simp_rw [hterm]
  have hcap : ∀ n ∈ irModes c0 L, ‖P.probeSymbol c0 L w n‖ ≤ 4 / (P.sqrtDisc * c0) :=
    fun n _ => P.norm_shellMultiplier_zero_le c0 hc hLpos w n
  have hcapnn : 0 ≤ 4 / (P.sqrtDisc * c0) := div_nonneg (by norm_num) (mul_pos P.sqrtDisc_pos hc).le
  calc ∑ n ∈ irModes c0 L, L⁻¹ ^ 2 * ‖P.probeSymbol c0 L w n‖
      ≤ ∑ _n ∈ irModes c0 L, L⁻¹ ^ 2 * (4 / (P.sqrtDisc * c0)) :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hcap n hn) (by positivity)
    _ = (L ^ 2)⁻¹ * ((irModes c0 L).card : ℝ) * (4 / (P.sqrtDisc * c0)) := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_irModes_le c0 hc hL) hcapnn

/-- **Volume-uniform bound of the left Gram vectors** (PROVEN). -/
theorem norm_probeGramU_sq_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ} (p : Fin (probeDim N)) :
    ‖P.probeGramU c0 L N p‖ ^ 2 ≤ (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0)) := by
  refine P.norm_probeGram_sq_le c0 hc hL _ _ fun n => ?_
  have hL0 : 0 ≤ L⁻¹ := inv_nonneg.mpr (by linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    RCLike.norm_conj, norm_inv, norm_samplePhase, inv_one, mul_one]

/-- **Volume-uniform bound of the right Gram vectors** (PROVEN). -/
theorem norm_probeGramV_sq_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ} (p : Fin (probeDim N)) :
    ‖P.probeGramV c0 L N p‖ ^ 2 ≤ (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0)) := by
  refine P.norm_probeGram_sq_le c0 hc hL _ _ fun n => ?_
  have hL0 : 0 ≤ L⁻¹ := inv_nonneg.mpr (by linarith)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0,
    norm_sqrtPhase, norm_samplePhase, mul_one]

end GMT20Parameters

end TiltedIsing.Impl.Reference
