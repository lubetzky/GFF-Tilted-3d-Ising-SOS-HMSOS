-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
import Mathlib.Tactic

/-! # Field-degree support of the free one-source step -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- A color contraction vanishes when a complete input slot vanishes at
the degree selected by the datum. This applies before taking any norms. -/
theorem sourceRGRawColorContraction_eq_zero_of_slot
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → SourceRGRawKernel)
    (i : Fin r) (hK : ∀ α x, K i (d.family.words i).length α x = 0) :
    sourceRGRawColorContraction g r d K = 0 := by
  have hp (y) : jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask K) y = 0 := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [sourceRGRawMaskedInput, hK]
  funext n α x
  unfold sourceRGRawColorContraction sourceRGRawSector
  split
  · simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hp]
  · rfl

/-- Positive contractions of a single quadratic source have zero coefficients
at each positive external degree (the proof of Proposition 5.31 [`prop:source-flow-bound`]). The field-free part
belongs to the source-only logarithm. -/
theorem sourceRGRawColorContraction_self_eq_zero_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (K : SourceRGRawKernel)
    (hK : ∀ n, n ≠ 2 → ∀ α x, K n α x = 0)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g 1 z.datum (fun _ => K) n α x = 0 := by
  by_cases he : n = z.datum.external
  · have hdeg : (z.datum.family.words 0).length ≠ 2 := by
      have ht := z.datum.total_degree
      simp only [Fin.sum_univ_one] at ht
      rw [z.datum.length]
      have hs := z.pairs_pos
      omega
    rw [sourceRGRawColorContraction_eq_zero_of_slot g z.datum (fun _ => K) 0
      (hK _ hdeg)]
    rfl
  · change (if h : n = z.datum.external then _ else 0) = 0
    rw [dite_eq_right he]

/-- In the positive-degree marked step of a quadratic source, every
surviving contraction has an ordinary endpoint (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarkedContraction_eq_branching_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V K : SourceRGRawKernel) (hK : ∀ n, n ≠ 2 → ∀ α x, K n α x = 0)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawMarkedContraction g V K n α x =
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        (Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑ i : Fin (r + 2),
            sourceRGRawColorContraction g (r + 2) d
              (Function.update (fun _ => V) i K) n α x := by
  simp only [sourceRGRawMarkedContraction,
    sourceRGRawColorContraction_self_eq_zero_of_quadratic g _ K hK hn α x,
    tsum_zero, zero_add]

/-- The actual inverse normalization in the one-source carry step is
bounded by one plus a quadratic error with the matched shared constant
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceNormalization_inv_norm_le_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 2) (j : ℕ) :
    ‖(O.prescribedHistory.normalization j)⁻¹‖ ≤ 1 + 2 * (C * O.dBeta ^ 2) := by
  let Dh := criticalHalfCutoff D
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  let t := C * O.dBeta ^ 2
  let z := R.z (j + 1)
  have he : O.referenceNormalization (j + 1) / O.referenceNormalization j - 1 = z :=
    h.ratio_eq_scalarJet j
  have hz : |z| ≤ t := he ▸ h.2.2 j
  have htz : -t ≤ z := (abs_le.mp hz).1
  have ht : 0 ≤ t := (abs_nonneg z).trans hz
  change t ≤ 1 / 2 at hsmall
  have hp : 0 < 1 + z := by linarith
  have hnorm : O.prescribedHistory.normalization j = ((1 + z : ℝ) : ℂ) := by
    rw [O.prescribedNormalization_eq_of_flowIsCausal hflow j]
    push_cast
    rfl
  change ‖(O.prescribedHistory.normalization j)⁻¹‖ ≤ 1 + 2 * t
  rw [hnorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, inv_eq_one_div,
    div_le_iff₀ hp]
  calc
    1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith [mul_nonneg ht (by linarith : 0 ≤ 1 - 2 * t)]
    _ ≤ (1 + 2 * t) * (1 + z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## Statement

The proof of Proposition 5.31 [`prop:source-flow-bound`] uses a quadratic free one-source remainder, annihilated
by every positive contraction with a positive external degree when it
is the only input. The quadratic support is the hypothesis on `K`.
The canonical one-input indices have strictly positive pair count.
The resulting marked contraction has only the branching terms, with
one marked slot and at least one ordinary slot, in the original signed sum.
The matched ratio estimate, together with the causal equality for the
prescribed history, gives the inverse bound with twice the same constant.
-/

end TiltedIsing.Impl.RG
