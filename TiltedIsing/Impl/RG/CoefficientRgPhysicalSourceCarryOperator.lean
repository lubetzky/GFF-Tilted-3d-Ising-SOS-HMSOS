-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeTrajectory
import Mathlib.Tactic

/-! # The uncontracted carry on the anchored remainder space -/

public section

namespace TiltedIsing.Impl.RG

/-- The uncontracted normalized half-scale step is a bounded linear
operator on the same weighted coefficient space used in the physical
source-flow recursion. The local bilinear coordinate at the source
has zero weight at both scales (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceAnchoredCarryOperator_of_causal
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C κ κa ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hκa : 0 ≤ κa) (hρ : 0 ≤ ρ) (j : ℕ) :
    let weight (j : ℕ) := sourceRGRawAnchoredRemainderWeight κ κa ρ (infraredScale D.shell j)
    ∃ T : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace, ‖T‖ ≤ 289 / 512 ∧
      ∀ (v : SourceRGRawSourceSpace) (K : SourceRGRawKernel),
        (∀ i, v i = (weight j i : ℂ) * K (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, T v i =
          (weight (j + 1) i : ℂ) * sourceRGRawNormalize (O.prescribedHistory.normalization j)
            K (2 * i.1 + 2) i.2.1 i.2.2 := by
  intro weight
  let ζ := O.prescribedHistory.normalization j
  let M (i : SourceRGRawSourceIndex) : ℂ := (weight (j + 1) i : ℂ) * (ζ⁻¹) ^ (i.1 + 1)
  let t (i : SourceRGRawSourceIndex) : ℂ := M i / (weight j i : ℂ)
  have hn (k : ℕ) (i : SourceRGRawSourceIndex) : 0 ≤ weight k i := by
    have hs : 0 ≤ infraredScale D.shell k := by
      exact div_nonneg D.shell.dStar.property.le (by positivity)
    unfold weight sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hζ : ‖ζ⁻¹‖ ≤ 17 / 16 := by
    have ht := O.sourceNormalization_inv_norm_le_of_causal hflow h (by linarith) j
    change ‖ζ⁻¹‖ ≤ _ at ht
    linarith
  have hM (i : SourceRGRawSourceIndex) : ‖M i‖ ≤ (289 / 512) * weight j i := by
    dsimp only [M]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _ _), norm_pow]
    have hs : 0 ≤ infraredScale D.shell j := by
      exact div_nonneg D.shell.dStar.property.le (by positivity)
    simpa only [weight, infraredScale_succ] using
      sourceRGRawAnchoredRemainderWeight_normalized_half_le hκ hκa hρ hs
        (norm_nonneg _) hζ i
  have ht (i : SourceRGRawSourceIndex) : ‖t i‖ ≤ 289 / 512 := by
    rcases (hn j i).eq_or_lt with hzero | hpos
    · simp only [t, ← hzero, Complex.ofReal_zero, div_zero, norm_zero]
      norm_num
    · rw [show t i = M i / (weight j i : ℂ) by rfl, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hn j i), div_le_iff₀ hpos]
      exact hM i
  have hterm (v : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) :
      ‖t i * v i‖ ≤ (289 / 512) * ‖v i‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)
  have hsum (v : SourceRGRawSourceSpace) : Summable fun i => ‖v i‖ := by
    simpa using v.2.summable
  have hsum' (v : SourceRGRawSourceSpace) : Summable fun i => ‖t i * v i‖ :=
    ((hsum v).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm v)
  let L : SourceRGRawSourceSpace →ₗ[ℂ] SourceRGRawSourceSpace :=
    { toFun := fun v => ⟨fun i => t i * v i, memℓp_gen (by simpa using hsum' v)⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext i
        exact mul_add _ _ _
      map_smul' := by
        intro c v
        apply Subtype.ext
        funext i
        change t i * (c * v i) = c * (t i * v i)
        ring }
  have hL (v : SourceRGRawSourceSpace) : ‖L v‖ ≤ (289 / 512) * ‖v‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    rw [← tsum_mul_left]
    exact (hsum' v).tsum_le_tsum (hterm v) ((hsum v).mul_left _)
  refine ⟨L.mkContinuous (289 / 512) hL, L.mkContinuous_norm_le (by norm_num) hL, ?_⟩
  intro v K hv i
  change t i * v i = _
  rw [hv i]
  have he : t i * (weight j i : ℂ) = M i := by
    rcases (hn j i).eq_or_lt with hzero | hpos
    · have hm : M i = 0 := by rw [← norm_eq_zero]; simpa [← hzero] using hM i
      simp [← hzero, hm]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [← mul_assoc, he]
  simp only [M, sourceRGRawNormalize, show (2 * i.1 + 2) / 2 = i.1 + 1 by omega, mul_assoc]
  rfl

end TiltedIsing.Impl.RG
