-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceReadout
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingPairing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMemorySplit
import Mathlib.Tactic

/-! # The physical source-flow conclusion from its one-step bounds -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The four local flavor coefficients of the derivative of the actual
sourced bulk recursion (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def coefficientRgPhysicalSourceReadout
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (w w' : Fin 2) : ℂ :=
  sourceRGRawBilinearReadout (sourceRGRawOneSource
    (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory
      O.initialInteraction δ₀ j) a) w w'

/-- One-step inputs of the conditional assembly on the actual sourced
bulk flow (the proof of Proposition 5.31 [`prop:source-flow-bound`]). The remainder lives in the weighted
coefficient chart, where the weight kills its local bilinear coordinate.
The free comparison controls the forcing when the final local readout
contains a single-child contraction. -/
structure CoefficientRgPhysicalSourceFlowInputsAt
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (κ ρ K C r : ℝ)
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace)
    (state free : ℕ → SourceRGRawSourceSpace) : Prop where
  causal : O.FlowIsCausal
  normalization : O.HasCausalNormalization K
  decay_small : 0 ≤ O.dBeta ∧ O.dBeta ≤ 1 ∧ K * O.dBeta ^ 2 ≤ 1 / 2
  constants : 1 ≤ C ∧ 0 < r ∧ r < (2 : ℝ) ^ (-(3 / 4 : ℝ))
  remainder : ∃ origin : ℤ × ℤ, ∀ j, ∃ representative : SourceRGRawKernel,
    (∀ i, state j i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
        representative (2 * i.1 + 2) i.2.1 (fun l => i.2.2 l + origin)) ∧
    ∀ (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
      (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      let actual := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ j) a
      let ψ := sourceRGRawOutgoingLowTest φ
      (∀ α, Summable (fun x => actual (2 * k + 2) α x * ψ α x) ∧
        Summable (fun x => representative (2 * k + 2) α x * ψ α x)) ∧
      (∑ α : Fin (2 * k + 2) → JetLeg, ∑' x, actual (2 * k + 2) α x * ψ α x) =
        ∑ α : Fin (2 * k + 2) → JetLeg, ∑' x, representative (2 * k + 2) α x * ψ α x
  scalar : ∀ j, S.ζ j = (O.prescribedHistory.normalization j)⁻¹
  step : S.Solves (coefficientRgPhysicalSourceReadout D O δ₀ a) state
  initial_readout : ‖coefficientRgPhysicalSourceReadout D O δ₀ a 0‖ ≤ C
  local_interaction : ∀ j, ‖S.α j‖ ≤ C * O.dBeta
  remainder_injection : ∀ j, ‖S.c j‖ ≤ C * O.dBeta
  remainder_readout : ∀ j, ‖S.b j‖ ≤ C
  remainder_step : ∀ j, ‖S.t j‖ ≤ r
  initial_defect : ‖state 0 - free 0‖ ≤ C * O.dBeta
  free_defect : ∀ j, ‖S.t j (free j) - free (j + 1)‖ ≤ C * O.dBeta * r ^ j
  free_readout : ∀ j, ‖S.b j (free j)‖ ≤ C * O.dBeta * r ^ j

/-- Conditional assembly of the physical affine recursion and growth
bound. The memory matrices are the unrolled step blocks. The forcing
uses those blocks and the same initial sourced remainder
(Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceFlowBound_of_inputs
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) {κ ρ K C r : ℝ}
    {S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace}
    {state free : ℕ → SourceRGRawSourceSpace}
    (h : CoefficientRgPhysicalSourceFlowInputsAt D O δ₀ a κ ρ K C r S state free) :
    let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
    let ζ (j : ℕ) := (O.prescribedHistory.normalization j)⁻¹
    let M := S.memory
    let H := S.forcing (state 0)
    let R := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    let d := O.dBeta
    (∀ j, Γ (j + 1) = ζ j • Γ j + ∑ k ∈ Finset.range (j + 1), M j k (Γ k) + H j) ∧
      (∀ Γ' : ℕ → Fin 2 → Fin 2 → ℂ, Γ' 0 = Γ 0 →
        (∀ j, Γ' (j + 1) = ζ j • Γ' j + ∑ k ∈ Finset.range (j + 1), M j k (Γ' k) + H j) →
        Γ' = Γ) ∧
      ∃ B > 0,
        (∀ j k, k ≤ j → ‖M j k‖ ≤ B * d * R ^ (j - k)) ∧
        (∀ j, ‖H j‖ ≤ B * d * R ^ j) ∧
        ∃ η : ℝ, 0 ≤ η ∧ η ≤ B * d ∧ ∀ j : ℕ, ‖Γ j‖ ≤ B * (2 : ℝ) ^ (η * (j : ℝ)) := by
  intro Γ ζ M H R d
  obtain ⟨hC, hr, hrR⟩ := h.constants
  obtain ⟨hd, hd₁, hsmall⟩ := h.decay_small
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hR : 0 < R := hr.trans hrR
  have hR₁ : R < 1 := by
    dsimp only [R]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrec (j) : Γ (j + 1) = ζ j • Γ j +
      ∑ k ∈ Finset.range (j + 1), M j k (Γ k) + H j := by
    have hstep := S.affineRecursion h.step j
    rw [h.scalar j] at hstep
    exact hstep
  refine ⟨hrec, fun Γ' hzero he => sourceFlowCoefficient_unique_of_affineRecursion
    Γ' Γ ζ M H he hrec hzero, ?_⟩
  let Bm := max C (C ^ 2 / r)
  let Bf := C * (C + C / (R - r)) + C
  let B₀ := Bm + Bf + 2 * |K|
  have hBm : 0 ≤ Bm := hC₀.trans (le_max_left _ _)
  have hBf : 0 ≤ Bf := by
    have : 0 ≤ R - r := sub_nonneg.mpr hrR.le
    dsimp only [Bf]
    positivity
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hmem j k (hkj : k ≤ j) : ‖M j k‖ ≤ B₀ * d * R ^ (j - k) := by
    refine (S.memory_le_of_small_injection hC₀ hd hr h.local_interaction
      h.remainder_readout h.remainder_injection h.remainder_step j k hkj).trans ?_
    have hle : Bm ≤ B₀ := by dsimp only [B₀]; linarith [abs_nonneg K]
    have hp := pow_le_pow_left₀ hr.le hrR.le (j - k)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hle hd) hp (pow_nonneg hr.le _) (mul_nonneg hB₀ hd)
  have hforce j : ‖H j‖ ≤ B₀ * d * R ^ j := by
    refine (S.forcing_le_of_free_trajectory hC₀ hd hr.le hrR h.remainder_readout
      h.remainder_step (state 0) free h.initial_defect h.free_defect h.free_readout j).trans ?_
    have hle : Bf ≤ B₀ := by dsimp only [B₀]; linarith [abs_nonneg K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hd) (pow_nonneg hR.le _)
  have hnormalize j : ‖ζ j‖ ≤ 1 + B₀ * d ^ 2 := by
    have hinv := O.sourceNormalization_inv_norm_le_of_causal h.causal h.normalization hsmall j
    have hle : 2 * K ≤ B₀ := by dsimp only [B₀]; linarith [le_abs_self K]
    have hm := mul_le_mul_of_nonneg_right hle (sq_nonneg d)
    dsimp only [ζ, d] at *
    linarith
  have ht j : ‖H j‖ ≤ B₀ * d :=
    (hforce j).trans (mul_le_of_le_one_right (mul_nonneg hB₀ hd) (pow_le_one₀ hR.le hR₁.le))
  obtain ⟨η, hη, hηle, hΓ⟩ := sourceFlowCoefficient_growth_rpow_of_affineRecursion
    Γ ζ M H hrec B₀ d R hB₀ hd hd₁ hR.le hR₁ hnormalize hmem ht
  let Bη := (2 * B₀ + B₀ / (1 - R)) / Real.log 2
  let B := max C (max B₀ Bη)
  have hCB : C ≤ B := le_max_left _ _
  have hBB : B₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hηB : Bη ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, zero_lt_one.trans_le (hC.trans hCB), ?_, ?_, η, hη,
    hηle.trans (mul_le_mul_of_nonneg_right hηB hd), ?_⟩
  · intro j k hkj
    exact (hmem j k hkj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB hd) (pow_nonneg hR.le _))
  · intro j
    exact (hforce j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB hd) (pow_nonneg hR.le _))
  · intro j
    exact (hΓ j).trans (mul_le_mul_of_nonneg_right
      ((max_le hC h.initial_readout).trans hCB) (Real.rpow_nonneg (by norm_num) _))

/-! ## Statement for the conditional assembly

* The local coefficient is the derivative in the supplied source
  direction of the actual matched recursion and is evaluated at zero
  quasiparticle momenta.
* The scalar multiplier is the causal inverse field ratio in
  `O.prescribedHistory.normalization`. The memory and forcing are
  built from the step blocks and the initial remainder.
* The equations hold at every finite scale. The rate in the bounds
  is the manuscript's `2 ^ (-(3 / 4))`. The growth exponent is
  nonnegative and bounded by a constant times `O.dBeta`.
* The single input bundle lists the remaining analytic work, the
  differentiated physical step, its local and remainder operator
  estimates, and the free initial comparison. The weighted
  representative is tied to the actual derivative by localized
  adapted tests.
-/

end TiltedIsing.Impl.RG
