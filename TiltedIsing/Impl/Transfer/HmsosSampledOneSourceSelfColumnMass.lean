-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfReadout
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Absolute single-child sums in the weighted source chart -/

public section

namespace TiltedIsing.Impl.RG

/-- A joint absolute bound on the signed single-child datum and output
position sums gives the exact normalized remainder operator. Each
datum is evaluated before summation, with the signed coefficient
preserved. The outgoing norm is bounded by the joint mass and the
operator vanishes on quadratic inputs (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfRemainderOperator_of_datumMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    let T (i : SourceRGRawSourceIndex) (z : JetKernelOneStepCanonicalSelfIndex)
        (k : SourceRGRawSourceIndex) :=
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) k : ℂ) *
        sourceRGRawNormalize ζ
          (sourceRGRawColorContraction g 1 z.datum
            (fun _ => sourceRGRawWeightedCoordinateKernel κ ρ s i))
          (2 * k.1 + 2) k.2.1 k.2.2
    let M (i : SourceRGRawSourceIndex) :=
      fun v : JetKernelOneStepCanonicalSelfIndex × SourceRGRawSourceIndex => ‖T i v.1 v.2‖
    (∀ i z, Summable fun k => M i (z, k)) →
    (∀ i, Summable fun z => ∑' k, M i (z, k)) →
    (∀ i, (∑' z, ∑' k, M i (z, k)) ≤ B) →
    ∃ L : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace,
      ‖L‖ ≤ B ∧
      (∀ v k, HasSum (fun i => v i * sourceRGRawSelfRemainderColumn g ζ κ ρ s i k) (L v k)) ∧
      ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
  intro T M hdatum hseries hbound
  have hcol (i : SourceRGRawSourceIndex) :
      Summable (fun k => ‖sourceRGRawSelfRemainderColumn g ζ κ ρ s i k‖) ∧
      (∑' k, ‖sourceRGRawSelfRemainderColumn g ζ κ ρ s i k‖) ≤ B := by
    have hM : Summable (M i) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hdatum i, hseries i⟩
    obtain ⟨hrow, htotal⟩ := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hM.prod_symm
    have he (k : SourceRGRawSourceIndex) :
        sourceRGRawSelfRemainderColumn g ζ κ ρ s i k = ∑' z, T i z k := by
      simp only [sourceRGRawSelfRemainderColumn, sourceRGRawSelfColumn,
        sourceRGRawNormalize, T, tsum_mul_left]
    have hle k : ‖sourceRGRawSelfRemainderColumn g ζ κ ρ s i k‖ ≤ ∑' z, M i (z, k) := by
      rw [he]
      exact norm_tsum_le_tsum_norm (hrow k)
    have hout := htotal.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine ⟨hout, (hout.tsum_le_tsum hle htotal).trans ?_⟩
    calc
      _ = ∑' u : SourceRGRawSourceIndex × JetKernelOneStepCanonicalSelfIndex, M i u.swap :=
        hM.prod_symm.tsum_prod.symm
      _ = ∑' u, M i u := (Equiv.prodComm _ _).tsum_eq (M i)
      _ = ∑' z, ∑' k, M i (z, k) := hM.tsum_prod
      _ ≤ B := hbound i
  exact sourceRGRawSelfRemainderOperator_of_columnBound g ζ κ ρ s hB
    (fun i => (hcol i).1) (fun i => (hcol i).2)

/-- Choose a source coefficient degree weight before the matched
member. The same choice pays the degree reserves for the counted
single-child and branching bounds, including the `1 / 64` operator
budget after the half-scale spatial estimate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceDegreeReserve_of_gramBound
    (cΓ Cmoment : ℝ) (hΓ : 0 ≤ cΓ) (hC : 0 ≤ Cmoment) :
    ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      ∀ j,
        let a := Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2)
        let τ := Real.sqrt cΓ / ρ
        0 ≤ a ∧ 0 ≤ τ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
          (2 * Cmoment) * (4 * jetKernelOneStepSelfConstant * τ ^ 2) ≤ 1 / 64 := by
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let B := 512 * Cmoment * jetKernelOneStepSelfConstant * cΓ
  let ρ₀ := 1 + max (20 * Real.sqrt cΓ) (Real.sqrt B)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hρ₀ : 0 < ρ₀ := by
    dsimp only [ρ₀]
    linarith [Real.sqrt_nonneg B, le_max_right (20 * Real.sqrt cΓ) (Real.sqrt B)]
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ D κFlow ρFlow K O hflow hnorm hsmall j a τ
  have hρpos := hρ₀.trans_le hρ
  have hρΓ : 20 * Real.sqrt cΓ ≤ ρ := by
    dsimp only [ρ₀] at hρ
    linarith [le_max_left (20 * Real.sqrt cΓ) (Real.sqrt B)]
  have hρB : Real.sqrt B ≤ ρ := by
    dsimp only [ρ₀] at hρ
    linarith [le_max_right (20 * Real.sqrt cΓ) (Real.sqrt B)]
  have hinv := O.sourceNormalization_inv_norm_le_of_causal hflow hnorm
    (hsmall.trans (by norm_num)) j
  have ha : a ≤ 3 / 4 := by
    dsimp only [a]
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hτ : τ ≤ 1 / 20 := by
    dsimp only [τ]
    rw [div_le_iff₀ hρpos]
    linarith
  refine ⟨Real.sqrt_nonneg _, div_nonneg (Real.sqrt_nonneg _) hρpos.le,
    by linarith, by linarith, ?_⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg B) hρB 2
  rw [Real.sq_sqrt hB] at hsq
  dsimp only [τ]
  rw [div_pow, Real.sq_sqrt hΓ, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hρpos)]
  dsimp [B] at hsq
  linarith

end TiltedIsing.Impl.RG
