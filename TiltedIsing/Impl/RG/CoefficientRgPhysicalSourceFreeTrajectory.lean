-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarrySum
import Mathlib.Tactic

/-! # The uncontracted trajectory of the free quadratic source remainder -/

public section

namespace TiltedIsing.Impl.RG

/-- Propagate the initial free remainder using the actual field ratios and
without positive contractions (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawFreeRemainderTrajectory
    (H : JetKernelPrescribedHistory) (K₀ : SourceRGRawKernel) : ℕ → SourceRGRawKernel
  | 0 => K₀
  | j + 1 => sourceRGRawNormalize (H.normalization j)
      (sourceRGRawFreeRemainderTrajectory H K₀ j)

/-- The comparison trajectory preserves quadratic degree, absolute
summability of the bilinear readout, and its zero local jet. Thus a
positive-degree contraction involving it has an ordinary endpoint
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawFreeRemainderTrajectory_quadratic_of_initial
    (H : JetKernelPrescribedHistory) (K₀ : SourceRGRawKernel)
    (hdegree : ∀ n, n ≠ 2 → ∀ α x, K₀ n α x = 0)
    (hzero : ∀ w w', sourceRGRawBilinearReadout K₀ w w' = 0)
    (hsum : ∀ w w' : Fin 2, Summable fun x : Fin 2 → ℤ × ℤ =>
      K₀ 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x)
    (j : ℕ) :
    let K := sourceRGRawFreeRemainderTrajectory H K₀ j
    (∀ n, n ≠ 2 → ∀ α x, K n α x = 0) ∧
    (∀ w w', sourceRGRawBilinearReadout K w w' = 0) ∧
    (∀ w w' : Fin 2, Summable fun x : Fin 2 → ℤ × ℤ =>
      K 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x) := by
  induction j with
  | zero => exact ⟨hdegree, hzero, hsum⟩
  | succ j ih =>
    obtain ⟨hdegree', hzero', hsum'⟩ := ih
    refine ⟨fun n hn α x => ?_, fun w w' => ?_, fun w w' => ?_⟩
    · simp only [sourceRGRawFreeRemainderTrajectory, sourceRGRawNormalize,
        hdegree' n hn α x, mul_zero]
    · simp only [sourceRGRawFreeRemainderTrajectory, sourceRGRawBilinearReadout,
        sourceRGRawNormalize, Nat.reduceDiv, pow_one, tsum_mul_left]
      have hz := hzero' w w'
      unfold sourceRGRawBilinearReadout at hz
      rw [hz, mul_zero]
    · simpa only [sourceRGRawFreeRemainderTrajectory, sourceRGRawNormalize, Nat.reduceDiv,
        pow_one] using (hsum' w w').mul_left (H.normalization j)⁻¹

/-- On the free trajectory the marked contraction at positive field degree
vanishes when the ordinary endpoint is zero. The single marked input has
quadratic degree and each branching contraction then has a zero slot
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawFreeRemainderTrajectory_contracted_eq_zero_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (H : JetKernelPrescribedHistory) (K₀ : SourceRGRawKernel)
    (hdegree : ∀ n, n ≠ 2 → ∀ α x, K₀ n α x = 0)
    (hzero : ∀ w w', sourceRGRawBilinearReadout K₀ w w' = 0)
    (hsum : ∀ w w' : Fin 2, Summable fun x : Fin 2 → ℤ × ℤ =>
      K₀ 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x)
    (j : ℕ) {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawMarkedContraction g 0 (sourceRGRawFreeRemainderTrajectory H K₀ j) n α x = 0 := by
  let K := sourceRGRawFreeRemainderTrajectory H K₀ j
  have hk : ∀ m, m ≠ 2 → ∀ β y, K m β y = 0 :=
    (sourceRGRawFreeRemainderTrajectory_quadratic_of_initial H K₀ hdegree hzero hsum j).1
  rw [sourceRGRawMarkedContraction_eq_branching_of_quadratic g 0 K hk hn]
  have hslot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      sourceRGRawColorContraction g (r + 2) d
        (Function.update (fun _ => (0 : SourceRGRawKernel)) i K) n α x = 0 := by
    obtain ⟨l, hl⟩ := exists_ne i
    rw [sourceRGRawColorContraction_eq_zero_of_slot g d _ l]
    · rfl
    · intro β y
      rw [Function.update_of_ne hl]
      rfl
  simp only [hslot, Finset.sum_const_zero, mul_zero, tsum_zero]

/-- Along the causal matched history the anchored mass of this trajectory
decays at the free carry rate (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). The
common normalization reserve is sufficient at every successive scale. -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceFreeRemainderTrajectory_le_of_causal
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C κ κa ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hκa : 0 ≤ κa) (hρ : 0 ≤ ρ)
    (K₀ : SourceRGRawKernel) :
    let mass (j : ℕ) (i : SourceRGRawSourceIndex) :=
      sourceRGRawAnchoredRemainderWeight κ κa ρ (infraredScale D.shell j) i *
        ‖sourceRGRawFreeRemainderTrajectory O.prescribedHistory K₀ j
          (2 * i.1 + 2) i.2.1 i.2.2‖
    Summable (mass 0) →
      ∀ j, Summable (mass j) ∧ (∑' i, mass j i) ≤ (289 / 512 : ℝ) ^ j * ∑' i, mass 0 i := by
  intro mass h₀ j
  induction j with
  | zero => exact ⟨h₀, by simp⟩
  | succ j ih =>
    obtain ⟨hs, hstep⟩ := O.sourceAnchoredRemainderCarry_succ_of_causal hflow h hsmall
      hκ hκa hρ j (sourceRGRawFreeRemainderTrajectory O.prescribedHistory K₀ j) ih.1
    refine ⟨hs, hstep.trans ?_⟩
    rw [pow_succ']
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih.2 (by norm_num : 0 ≤ (289 / 512 : ℝ))

end TiltedIsing.Impl.RG
