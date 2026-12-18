-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCarryOperator
import Mathlib.Tactic

/-! # The free source trajectory in the coefficient space -/

public section

namespace TiltedIsing.Impl.RG

/-- The normalized free comparison is a solution of the uncontracted
linear carry on the weighted coefficient space. In particular the
decay factor applies to the norm used by the short-memory forcing
estimate (Proposition 5.31 [`prop:source-flow-bound`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceFreeRemainderChart_of_causal
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C κ κa ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hκa : 0 ≤ κa) (hρ : 0 ≤ ρ)
    (K₀ : SourceRGRawKernel) :
    let weight (j : ℕ) := sourceRGRawAnchoredRemainderWeight κ κa ρ (infraredScale D.shell j)
    let K := sourceRGRawFreeRemainderTrajectory O.prescribedHistory K₀
    Summable (fun i : SourceRGRawSourceIndex => weight 0 i * ‖K₀ (2 * i.1 + 2) i.2.1 i.2.2‖) →
      ∃ (T : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
        (free : ℕ → SourceRGRawSourceSpace),
        (∀ j i, free j i = (weight j i : ℂ) * K j (2 * i.1 + 2) i.2.1 i.2.2) ∧
        (∀ j, ‖T j‖ ≤ 289 / 512 ∧ T j (free j) = free (j + 1)) ∧
        ∀ j, ‖free j‖ ≤ (289 / 512 : ℝ) ^ j * ‖free 0‖ := by
  intro weight K h₀
  have hcarry j := O.sourceAnchoredCarryOperator_of_causal hflow h hsmall hκ hκa hρ j
  dsimp only at hcarry
  choose T hT hstep using hcarry
  have hmass := O.sourceFreeRemainderTrajectory_le_of_causal hflow h hsmall hκ hκa hρ K₀ h₀
  let coeff (j : ℕ) (i : SourceRGRawSourceIndex) : ℂ :=
    (weight j i : ℂ) * K j (2 * i.1 + 2) i.2.1 i.2.2
  have hn (j : ℕ) (i : SourceRGRawSourceIndex) : 0 ≤ weight j i := by
    have hs : 0 ≤ infraredScale D.shell j := div_nonneg D.shell.dStar.property.le (by positivity)
    unfold weight sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hnorm (j : ℕ) (i : SourceRGRawSourceIndex) :
      ‖coeff j i‖ = weight j i * ‖K j (2 * i.1 + 2) i.2.1 i.2.2‖ := by
    simp only [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn j i)]
  let free (j : ℕ) : SourceRGRawSourceSpace :=
    ⟨coeff j, memℓp_gen (by
      simpa only [ENNReal.toReal_one, Real.rpow_one, hnorm] using (hmass j).1)⟩
  have he j i : free j i = coeff j i := rfl
  refine ⟨T, free, he, ?_, ?_⟩
  · intro j
    refine ⟨hT j, ?_⟩
    apply Subtype.ext
    funext i
    exact hstep j (free j) (K j) (he j) i
  · intro j
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_one, div_one, Real.rpow_one, he, hnorm] using (hmass j).2

end TiltedIsing.Impl.RG
