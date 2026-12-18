-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingCount
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import Mathlib.Tactic

/-! # Taylor summation of the signed retained-field Wick rows -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

/-- Turn a joint absolute sum over basis readouts into a power series
for the sum over the original rows. This uses the ordered source basis
in each degree and preserves its coefficient bound. -/
theorem coefficientRgSource_hasPowerSeries_tsum_of_weightedBasis
    {I : Type*} {E : Finset CoefficientRgEdge}
    (f : I → CoefficientRgFiniteSource E → ℂ) {R : NNReal} (hR : 0 < R)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ)))
    (h : Summable fun a : I × ℕ =>
      (∑ e : Fin a.2 → E, ‖coefficientRgSourceTaylorReadout (f a.1) e‖) * (R : ℝ) ^ a.2) :
    ∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall (fun A => ∑' i, f i A) p 0 R ∧
      (∀ A ∈ Metric.ball (0 : CoefficientRgFiniteSource E) (R : ℝ), Summable fun i => ‖f i A‖) ∧
      ∀ n, ‖p n‖ * (R : ℝ) ^ n ≤ ∑' i,
        (∑ e : Fin n → E, ‖coefficientRgSourceTaylorReadout (f i) e‖) * (R : ℝ) ^ n := by
  classical
  let q (i : I) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f i) 0
  have hQ : Summable fun a : I × ℕ => ‖q a.1 a.2‖ * (R : ℝ) ^ a.2 :=
    h.of_nonneg_of_le (fun _ => by positivity) (fun a => mul_le_mul_of_nonneg_right
      (coefficientRgSourceTaylor_operatorNorm_le (f a.1) a.2) (by positivity))
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hq (i : I) : HasFPowerSeriesOnBall (f i) (q i) 0 R := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant (f i) hR' (hf i)
    exact hQ.prod_factor i
  refine ⟨firstSourceSumPowerSeries q, firstSource_hasFPowerSeriesOnBall_tsum f q 0 R hR hq hQ, ?_, ?_⟩
  · intro A hA
    have hnorm : ‖A‖ < (R : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hA
    have hball : A ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (R : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
      exact hnorm
    let g (a : I × ℕ) := ‖q a.1 a.2 (fun _ => A)‖
    have hg : Summable g := hQ.of_nonneg_of_le (fun a => norm_nonneg _) (fun a => by
      refine ((q a.1 a.2).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm.le _) (norm_nonneg _))
    refine hg.prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    have hi := (hq i).hasSum hball
    simp only [zero_add] at hi
    rw [← hi.tsum_eq]
    exact norm_tsum_le_tsum_norm (hg.prod_factor i)
  · intro n
    have hn := h.prod_symm.prod_factor n
    have hqn : Summable fun i => ‖q i n‖ := by
      have := ((hQ.prod_symm.prod_factor n).mul_right ((R : ℝ) ^ n)⁻¹)
      simpa only [Prod.swap, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR'.ne'), mul_one] using this
    calc
      _ ≤ (∑' i, ‖q i n‖) * (R : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hqn) (by positivity)
      _ = ∑' i, ‖q i n‖ * (R : ℝ) ^ n := tsum_mul_right.symm
      _ ≤ _ := (hqn.mul_right _).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right
        (coefficientRgSourceTaylor_operatorNorm_le (f i) n) (by positivity)) hn

/-- The BBF histories with the retained-word permutation and summed
internal coordinates of one canonical color datum. -/
abbrev SourceRGOutgoingWickIndex {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
  Equiv.Perm (Fin d.external) ×
    (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
    JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex

/-- One signed term of the raw contraction at a fixed outgoing word.
The retained-word permutation carries its sign and its own averaging
factor. The separate datum normalization still accounts for complete
fermion factorials (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def sourceRGOutgoingWickTerm
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → SourceRGRawKernel) (α : Fin d.external → JetLeg)
    (x : Fin d.external → ℤ × ℤ) (u : SourceRGOutgoingWickIndex d) : ℂ :=
  let (π, z, h) := u
  let X := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
  let C := jetKernelOneStepCovariance G.value z
  ((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
    (jetKernelOneStepDatumNormalization d.family *
      (jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask K) X *
        renormalizedVertexBBFChannel d.family C h.1.val h.2.val))

private theorem sum_wickChannels_eq_cumulant {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    (∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      renormalizedVertexBBFChannel a C h.1.val h.2.val) = renormalizedVertexCumulant a C := by
  classical
  let T := wickSpanningTrees (V := Fin (r + 1))
  let W (S : Finset (ForestPair (Fin (r + 1)))) :=
    compatibleContractionHistories S.toList a.blackVertex a.whiteVertex
  let row (S : Finset (ForestPair (Fin (r + 1)))) (c : ContractionHistory q S.toList.length) :=
    renormalizedVertexBBFChannel a C S c
  let outer (S : Finset (ForestPair (Fin (r + 1)))) := ∑ c ∈ W S, row S c
  calc
    _ = ∑ S : T, ∑ c : W S.val, row S.val c.val := by
      rw [Fintype.sum_sigma]
    _ = ∑ S : T, outer S.val :=
      Finset.sum_congr rfl (fun S _ => Finset.sum_coe_sort (W S.val) (row S.val))
    _ = ∑ S ∈ T, outer S := Finset.sum_coe_sort T outer
    _ = _ := (renormalizedVertexCumulant_eq_bbf a heven C).symm

set_option backward.isDefEq.respectTransparency false in
/-- Absolute summation over the original Wick histories gives the raw
canonical color contraction on its retained sector. -/
theorem sourceRGRawColorContraction_hasSum_of_wickRows
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → SourceRGRawKernel) (α : Fin d.external → JetLeg)
    (x : Fin d.external → ℤ × ℤ)
    (h : Summable fun u => ‖sourceRGOutgoingWickTerm G d K α x u‖) :
    HasSum (sourceRGOutgoingWickTerm G d K α x)
      (sourceRGRawColorContraction G (r + 1) d K d.external α x) := by
  classical
  let f := sourceRGOutgoingWickTerm G d K α x
  have hf : Summable f := h.of_norm
  suffices he : (∑' u, f u) = sourceRGRawColorContraction G (r + 1) d K d.external α x by
    rw [← he]
    exact hf.hasSum
  change (∑' u, f u) = sourceRGRawSector (n := d.external)
    (jetKernelOneStepAlternatingContraction d.family G.value
      (sourceRGRawMaskedInput d.family d.mask K)) d.external α x
  rw [sourceRGRawSector, dite_eq_left rfl]
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  rw [hf.tsum_prod, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  have hp := hf.prod_factor π
  let a := (d.external.factorial : ℂ)⁻¹
  let b := (Equiv.Perm.sign π : ℂ)
  let c := jetKernelOneStepDatumNormalization d.family
  let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let K' := sourceRGRawMaskedInput d.family d.mask K
  let X (z : I) := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
  let C (z : I) := jetKernelOneStepCovariance G.value z
  let A (z : I) := jetKernelOneStepInputProduct d.family K' (X z)
  let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  have heven (i : Fin (r + 1)) : Even (d.family.words i).length := by
    rw [d.length]
    exact d.even i
  have hC (z : I) : (∑ h : Hist, renormalizedVertexBBFChannel d.family (C z) h.1.val h.2.val) =
      renormalizedVertexCumulant d.family (C z) :=
    sum_wickChannels_eq_cumulant (q := d.pairs) (n := d.external) d.family heven (C z)
  have hz (z : I) : (∑ h : Hist, f (π, z, h)) =
      (a * b) * (c * (A z * renormalizedVertexCumulant d.family (C z))) := by
    change (∑ h : Hist, (a * b) * (c * (A z *
      renormalizedVertexBBFChannel d.family (C z) h.1.val h.2.val))) = _
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hC]
  rw [hp.tsum_prod]
  change (∑' z : I, ∑' h : Hist, f (π, z, h)) = _
  calc
    _ = ∑' z : I, (a * b) * (c * (A z * renormalizedVertexCumulant d.family (C z))) := by
      apply tsum_congr
      intro z
      rw [tsum_fintype]
      exact hz z
    _ = a * (b * (c * ∑' z : I, A z * renormalizedVertexCumulant d.family (C z))) := by
      rw [tsum_mul_left, tsum_mul_left, mul_assoc]
    _ = _ := rfl

/-- A joint basis majorant of the actual signed BBF rows produces the
color contraction series at a retained coordinate. Its Taylor mass is
bounded by the same joint sum used to justify the contraction. -/
theorem sourceRGRawColorContraction_hasPowerSeries_of_wickRows
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {E : Finset CoefficientRgEdge}
    (K : CoefficientRgFiniteSource E → Fin (r + 1) → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    {R : NNReal} (hR : 0 < R) :
    let f (u : SourceRGOutgoingWickIndex d) (A : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm G d (K A) α x u
    (∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ))) →
    (Summable fun a : SourceRGOutgoingWickIndex d × ℕ =>
      (∑ e : Fin a.2 → E, ‖coefficientRgSourceTaylorReadout (f a.1) e‖) * (R : ℝ) ^ a.2) →
    ∃ P : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall (fun A => sourceRGRawColorContraction G (r + 1) d (K A)
        d.external α x) P 0 R ∧
      ∀ n, ‖P n‖ * (R : ℝ) ^ n ≤ ∑' i,
        (∑ e : Fin n → E, ‖coefficientRgSourceTaylorReadout (f i) e‖) * (R : ℝ) ^ n := by
  intro f hf h
  obtain ⟨P, hP, hsum, hbound⟩ := coefficientRgSource_hasPowerSeries_tsum_of_weightedBasis f hR hf h
  refine ⟨P, hP.congr (fun A hA => ?_), hbound⟩
  have hball : A ∈ Metric.ball (0 : CoefficientRgFiniteSource E) (R : ℝ) := by
    rw [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal] at hA
    exact hA
  exact (sourceRGRawColorContraction_hasSum_of_wickRows G d (K A) α x (hsum A hball)).tsum_eq

end TiltedIsing.Impl.RG

end
