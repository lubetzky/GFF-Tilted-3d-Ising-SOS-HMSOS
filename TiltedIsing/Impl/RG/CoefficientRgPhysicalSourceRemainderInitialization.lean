-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeRemainderChart
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalization
import Mathlib.Tactic

/-! # Starting the free comparison after physical source localization -/

public section

namespace TiltedIsing.Impl.RG

/-- Subtract the degree-two zero-jet source term at the source origin
(Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGRawMarginalRemainder
    (K : SourceRGRawKernel) : SourceRGRawKernel := by
  classical
  exact fun n α x =>
    K n α x - if n = 2 ∧ jetWordOrder α = 0 ∧ x = 0 then ∑' y, K n α y else 0

/-- Each physical flavor-pair readout vanishes after subtraction whenever
the unsubtracted bilinear positions are absolutely summable. -/
theorem sourceRGRawMarginalRemainder_readout_eq_zero
    (K : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable fun x : Fin 2 → ℤ × ℤ =>
      K 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x) :
    sourceRGRawBilinearReadout (sourceRGRawMarginalRemainder K) w w' = 0 := by
  classical
  have hz : jetWordOrder
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] = 0 := by
    simp [jetWordOrder, Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero]
  simpa only [sourceRGRawBilinearReadout, sourceRGRawMarginalRemainder, and_self,
    hz, and_true, true_and, sourceBilinearLocal] using sourceBilinearRemainder_tsum_of_summable h

/-- The weighted state is insensitive to the localized marginal term.
Its degree-two zero-jet weight contains the first moment about the source
(Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawMarginalRemainder_anchoredCoordinate
    (K : SourceRGRawKernel) (κ κa ρ s : ℝ) (i : SourceRGRawSourceIndex) :
    let weight := (sourceRGRawAnchoredRemainderWeight κ κa ρ s i : ℂ)
    weight * sourceRGRawMarginalRemainder K (2 * i.1 + 2) i.2.1 i.2.2 =
      weight * K (2 * i.1 + 2) i.2.1 i.2.2 := by
  classical
  intro weight
  by_cases h : 2 * i.1 + 2 = 2 ∧ jetWordOrder i.2.1 = 0 ∧ i.2.2 = 0
  · have hn : i.1 = 0 := by omega
    have hw : weight = 0 := by
      simp [weight, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
        hn, h.2.1, h.2.2, rgIntegerDisplacement]
    simp only [hw, zero_mul]
  · simp only [sourceRGRawMarginalRemainder, ite_eq_right h, sub_zero]

/-- Start the causal free carry from the localized representative of a
specified initial coefficient state. The weighted initial state agrees
exactly, while the ensuing free carry has the existing half-scale norm
bound (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceFreeRemainderChart_of_initialState
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C κ κa ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hκa : 0 ≤ κa) (hρ : 0 ≤ ρ)
    (K₀ : SourceRGRawKernel) (v : SourceRGRawSourceSpace) :
    let weight (j : ℕ) := sourceRGRawAnchoredRemainderWeight κ κa ρ (infraredScale D.shell j)
    let K := sourceRGRawFreeRemainderTrajectory O.prescribedHistory (sourceRGRawMarginalRemainder K₀)
    (∀ i, v i = (weight 0 i : ℂ) * K₀ (2 * i.1 + 2) i.2.1 i.2.2) →
      ∃ (T : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
        (free : ℕ → SourceRGRawSourceSpace),
        free 0 = v ∧
        (∀ j i, free j i = (weight j i : ℂ) * K j (2 * i.1 + 2) i.2.1 i.2.2) ∧
        (∀ j, ‖T j‖ ≤ 289 / 512 ∧ T j (free j) = free (j + 1)) ∧
        ∀ j, ‖free j‖ ≤ (289 / 512 : ℝ) ^ j * ‖v‖ := by
  intro weight K hv
  have hcoord (i : SourceRGRawSourceIndex) :
      (weight 0 i : ℂ) * sourceRGRawMarginalRemainder K₀ (2 * i.1 + 2) i.2.1 i.2.2 = v i := by
    rw [hv i]
    exact sourceRGRawMarginalRemainder_anchoredCoordinate K₀ κ κa ρ (infraredScale D.shell 0) i
  have hsum : Summable fun i : SourceRGRawSourceIndex =>
      weight 0 i * ‖sourceRGRawMarginalRemainder K₀ (2 * i.1 + 2) i.2.1 i.2.2‖ := by
    have hterm (i : SourceRGRawSourceIndex) :
        weight 0 i * ‖sourceRGRawMarginalRemainder K₀ (2 * i.1 + 2) i.2.1 i.2.2‖ =
          ‖v i‖ := by
      have hs : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
      have hw : 0 ≤ weight 0 i := by
        unfold weight sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
          sourceRGRawSourceWeight jetPositionWeight
        split <;> positivity
      rw [← hcoord i, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    simp_rw [hterm]
    simpa using v.property.summable
  obtain ⟨T, free, hfree, hstep, hnorm⟩ :=
    O.sourceFreeRemainderChart_of_causal hflow h hsmall hκ hκa hρ _ hsum
  have he : free 0 = v := by
    apply Subtype.ext
    funext i
    exact (hfree 0 i).trans (hcoord i)
  exact ⟨T, free, he, hfree, hstep, fun j => he ▸ hnorm j⟩

end TiltedIsing.Impl.RG
