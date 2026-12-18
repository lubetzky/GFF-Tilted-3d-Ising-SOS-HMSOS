-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceRealMarks
import TiltedIsing.Impl.RG.CoefficientRgCausalTwoHistoryReadout
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.CriticalFlowReferenceTrimReality
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import Mathlib.Tactic

/-! # Signed real restriction of the finite causal reference beta -/

public section

namespace TiltedIsing.Impl.RG

open Set Metric
open scoped ComplexConjugate

/-- The complex prefix beta uses the same terminal normalization as the
complex output in the beta split (§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferencePrefixBeta_eq_output
    (D : AdaptedInfraredCutoffData) (j : ℕ) (v : Fin (j + 1) → ℂ) :
    let l := criticalExtendComplexPrefix v
    let z := criticalComplexScalarHistory D l
    (coefficientRgComplexReferencePrefixBeta D j v) =
      (criticalComplexOutputReadout D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z true j).2.2 - l j := by
  intro l z
  have hz := criticalComplexScalarHistory_eq_prescribedScalar D l j
  change z (j + 1) = criticalComplexPrescribedScalar D l z j at hz
  unfold coefficientRgComplexReferencePrefixBeta criticalComplexPrescribedReferenceBeta
    criticalComplexOutputReadout
  rw [JetKernel.localReadout_normalize, hz]
  change criticalComplexPrescribedQuartic D l z j /
      (1 + criticalComplexPrescribedScalar D l z j) ^ 2 - l j =
    (1 + criticalComplexPrescribedScalar D l z j)⁻¹ ^ 2 *
        criticalComplexPrescribedQuartic D l z j - l j
  rw [div_eq_mul_inv, inv_pow, mul_comm]

/-- Once the first kinetic quotient is common to both flavours, the
sampled physical reality relation forces it to be real. This takes
prescribed real scalar ratios, before making the causal substitution
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgReferenceScalar_im_eq_zero_of_commonSlope
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ)
    (h : ∃ a : ℂ, ∀ w : Fin 2,
      ((criticalCanonicalReferenceUnrescaled D l z j).localReadout
        (infraredScale D.shell (j + 1))).slope w 0 =
        a * linearDispersion D.shell w (jetMomentumBasis 0)) :
    (((criticalCanonicalReferenceUnrescaled D l z j).localReadout
      (infraredScale D.shell (j + 1))).slope 0 0 /
      linearDispersion D.shell 0 (jetMomentumBasis 0)).im = 0 := by
  obtain ⟨a, ha⟩ := h
  let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
  have hL : L ≠ 0 := by
    intro hzero
    have he : D.shell.differential 0 (jetMomentumBasis 0) = D.shell.differential 0 0 := by
      rw [map_zero]
      exact hzero
    simpa [jetMomentumBasis] using (D.shell.differential_bijective 0).1 he
  have hreal := (criticalCanonicalReferenceUnrescaled_localReadout_real D l z j).2.1 0 0
  change ((criticalCanonicalReferenceUnrescaled D l z j).localReadout
        (infraredScale D.shell (j + 1))).slope 1 0 =
      -star (((criticalCanonicalReferenceUnrescaled D l z j).localReadout
        (infraredScale D.shell (j + 1))).slope 0 0) at hreal
  rw [ha 1, ha 0, D.linear_minus_reflection] at hreal
  change a * -star L = -star (a * L) at hreal
  rw [star_mul, mul_neg, neg_inj, mul_comm (star L)] at hreal
  have haReal : a = star a := mul_right_cancel₀ (by simpa using hL) hreal
  have him := congrArg Complex.im haReal
  rw [ha 0, mul_div_cancel_right₀ _ hL]
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The real normalized beta in the cancellation input agrees with
the real beta of the causal matching proof whenever their signed
unrescaled symbols agree at the physical prefixes. Both scalar
recursions take the real part of the same quotient
(§5.4.1 [`sec:infrared-scales`]; eq. (5.17) [`eq:reference-constant-history`]). -/
theorem coefficientRgCausalReferenceBeta_eq_normalizedPure_of_symbols
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization Dh ref l
    (∀ j, ∃ a : ℝ, 0 < a ∧
      (criticalReferenceUnrescaled Dh ref l R.z j).SymbolEquivalent a
        (criticalCanonicalReferenceUnrescaled D l R.z j)) →
    ∀ j, sourceCausalReferenceBeta Dh ref l j = normalizedPureReferenceBeta D l j := by
  intro Dh ref R hsymbol j
  let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  have hext (n : ℕ) (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
      criticalExtendPrefix (fun i : Fin (n + 1) => u i.val) k = u k :=
    dite_eq_left (Nat.lt_succ_of_le hk)
  have hz : S.z = R.z := by
    funext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [S.z_zero, R.z_zero]
      | succ n =>
        have hs : S.z (n + 1) = criticalReferenceScalarReadout D n
            (criticalCanonicalReferenceUnrescaled D l R.z n) := by
          rw [(S.step n).1]
          change criticalReferenceScalarReadout D n
            (criticalCanonicalReferenceUnrescaled D
              (criticalExtendPrefix (fun i : Fin (n + 1) => l i.val))
              (criticalExtendPrefix (fun i : Fin (n + 1) => S.z i.val)) n) = _
          rw [criticalCanonicalReferenceUnrescaled_congr_prefix D n (hext n l)
            (fun i hi => (hext n S.z i hi).trans (ih i (Nat.lt_succ_of_le hi)))]
        have hR : R.z (n + 1) = criticalReferenceScalarReadout Dh n
            (criticalReferenceUnrescaled Dh ref l R.z n) := by
          rw [(R.step n).1]
          exact congrArg (criticalReferenceScalarReadout Dh n)
            (criticalReferenceUnrescaled_congr_prefix Dh ref n (hext n l) (hext n R.z))
        obtain ⟨a, ha, hcomp⟩ := hsymbol n
        rw [hs, hR, criticalReferenceScalarReadout, criticalReferenceScalarReadout,
          hcomp.localReadout_eq ha (infraredScale Dh.shell (n + 1))]
        rfl
  obtain ⟨a, ha, hcomp⟩ := hsymbol j
  change ((criticalReferenceUnrescaled Dh ref l R.z j).localReadout
      (infraredScale Dh.shell (j + 1))).quartic.re / (1 + R.z (j + 1)) ^ 2 - l j =
    ((criticalCanonicalReferenceUnrescaled D l S.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + S.z (j + 1)) ^ 2 - l j
  rw [hz, hcomp.localReadout_eq ha (infraredScale Dh.shell (j + 1))]
  rfl

/-- The signed comparison on each real prefix gives the real-part
identity needed to apply Cauchy to the actual complex reference beta.
The scalar quotient is required to be real on these same prefixes
(§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalReferencePrefixBeta_eq_re_of_symbols
    (D : AdaptedInfraredCutoffData) (j : ℕ) (v : Fin (j + 1) → ℝ) :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let l := criticalExtendPrefix v
    let R := sourceCriticalNormalization Dh ref l
    (∀ k, ∃ a : ℝ, 0 < a ∧
      (criticalReferenceUnrescaled Dh ref l R.z k).SymbolEquivalent a
        (criticalCanonicalReferenceUnrescaled D l R.z k)) →
    (∀ k, (((criticalCanonicalReferenceUnrescaled D l R.z k).localReadout
      (infraredScale D.shell (k + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)).im = 0) →
    coefficientRgCausalReferencePrefixBeta Dh ref j v =
      (coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ))).re := by
  intro Dh ref l R hsymbol him
  have hprefix : criticalExtendComplexPrefix (fun i => (v i : ℂ)) =
      fun k => (l k : ℂ) := by
    funext k
    by_cases hk : k < j + 1 <;> simp [criticalExtendComplexPrefix, l, criticalExtendPrefix, hk]
  have hz := coefficientRgComplexScalarHistory_of_referenceSymbols D l hsymbol him
  have hb := coefficientRgComplexReferenceQuartic_eq_real_of_symbols D l hsymbol hz j
  rw [coefficientRgComplexReferencePrefixBeta_eq_output, hprefix, hb, Complex.ofReal_re]
  rfl


/-- Phase-independent inputs for the pure-reference fields of the
two-history argument. The marked bound and analyticity are on the actual
complex finite-prefix beta, uniformly in the prefix. -/
structure CoefficientRgCausalReferenceInputsAt
    (D : AdaptedInfraredCutoffData) (e θ A : ℝ) : Prop where
  analytic : ∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e))
  mark : ∀ j (v : Fin (j + 1) → ℂ), ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
    ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
      A * θ ^ (j - k.val) * e
  symbols :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    ∀ (l : ℕ → ℝ), (∀ k, |l k| ≤ 3 * e) →
      let R := sourceCriticalNormalization Dh ref l
      ∀ j, ∃ a : ℝ, 0 < a ∧
        (criticalReferenceUnrescaled Dh ref l R.z j).SymbolEquivalent a
          (criticalCanonicalReferenceUnrescaled D l R.z j)
  commonSlope :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    ∀ (l : ℕ → ℝ), (∀ k, |l k| ≤ 3 * e) →
      let R := sourceCriticalNormalization Dh ref l
      ∀ j, ∃ a : ℂ, ∀ w : Fin 2,
        ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
          (infraredScale D.shell (j + 1))).slope w 0 =
          a * linearDispersion D.shell w (jetMomentumBasis 0)

/-- On the physical Kasteleyn chart, S2 and the signed prefix inputs supply
both reference terms of the two-history estimate (eq. (5.17) [`eq:reference-constant-history`]). The chart is chosen before the radius
and the common bound. -/
theorem coefficientRgCausalReferenceBounds_of_prefixInputs_and_S2
    (hS2 : S2) (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hchart : S2PhysicalChart F y D) {e₀ r θ A : ℝ}
    (he₀ : 0 < e₀) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθr : θ < criticalTailRatio)
    (hA : 0 ≤ A)
    (hinputs : ∀ e, 0 < e → e ≤ e₀ → CoefficientRgCausalReferenceInputsAt D e θ A) :
    ∃ e₁ B : ℝ, 0 < e₁ ∧ e₁ ≤ e₀ ∧ 0 < B ∧ ∀ e, 0 < e → e ≤ e₁ →
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    (∀ t : ℝ, |t| ≤ e → ∀ j,
      |sourceCausalReferenceBeta Dh ref (fun _ => t) j| ≤
        B * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ))) ∧
    (∀ H H' : SourceCriticalHistory,
      SourceCriticalHistorySmall H e r → SourceCriticalHistorySmall H' e r →
      H.lambda 0 = H'.lambda 0 → ∀ j,
      criticalFlowHistoryWeight j *
        |sourceCausalReferenceBeta Dh ref H'.lambda j - sourceCausalReferenceBeta Dh ref H.lambda j| ≤
        B * e * (sourceCriticalHistoryDistance H H').toReal) := by
  obtain ⟨ε, C, hε, hC, hS2At⟩ := s2At_of_S2 hS2 w F hsource y D hchart
  let c := criticalFlowHistoryDecayConstant
  let B := C + ((A * c + A * c ^ 2) * (1 - θ / criticalTailRatio)⁻¹ +
    (5 * C + A * (1 - θ)⁻¹) * c)
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hθ₁ : θ < 1 := hθr.trans criticalTailRatio_lt_one
  have hG : 0 ≤ (1 - θ / criticalTailRatio)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (div_le_one_of_le₀ hθr.le criticalTailRatio_pos.le))
  have hE : 0 ≤ 5 * C + A * (1 - θ)⁻¹ :=
    add_nonneg (mul_nonneg (by norm_num) hC.le) (mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hθ₁.le)))
  have hB : C ≤ B := by
    apply le_add_of_nonneg_right
    exact add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hA hc)
      (mul_nonneg hA (sq_nonneg c))) hG) (mul_nonneg hE hc)
  refine ⟨min e₀ (ε / 2), B, lt_min he₀ (half_pos hε), min_le_left _ _,
    hC.trans_le hB, ?_⟩
  intro e he he₁ Dh ref
  have h := hinputs e he (he₁.trans (min_le_left _ _))
  have hε' : 2 * e ≤ ε := by linarith [he₁.trans (min_le_right e₀ (ε / 2))]
  have hcancel (j : ℕ) (t : ℝ) (ht : |t| ≤ 2 * e) :
      |sourceCausalReferenceBeta Dh ref (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
    rw [coefficientRgCausalReferenceBeta_eq_normalizedPure_of_symbols D (fun _ => t)
      (h.symbols (fun _ => t) (fun _ => ht.trans (by linarith))) j]
    exact hS2At t (ht.trans hε') j
  constructor
  · intro t ht j
    exact (hcancel j t (ht.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
        (Real.rpow_nonneg (by norm_num) _))
  · intro H H' hH hH' h₀ j
    have hreal (v : Fin (j + 1) → ℝ) (hv : ‖v‖ < 3 * e) :
        coefficientRgCausalReferencePrefixBeta Dh ref j v =
          (coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ))).re := by
      let l := criticalExtendPrefix v
      have hl (k : ℕ) : |l k| ≤ 3 * e := by
        by_cases hk : k < j + 1
        · simpa only [l, criticalExtendPrefix, dite_eq_left hk, Real.norm_eq_abs] using
            (norm_le_pi_norm v ⟨k, hk⟩).trans hv.le
        · simp [l, criticalExtendPrefix, hk, he.le]
      exact coefficientRgCausalReferencePrefixBeta_eq_re_of_symbols D j v (h.symbols l hl)
        (fun k => coefficientRgReferenceScalar_im_eq_zero_of_commonSlope D l _ k (h.commonSlope l hl k))
    refine (coefficientRgCausalReferenceBeta_difference_of_complexMarks Dh ref j
      (coefficientRgComplexReferencePrefixBeta D j) he hr hθ hθr hA hC.le (h.analytic j)
      hreal (h.mark j) (hcancel j) hH hH' h₀).trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ he.le) ENNReal.toReal_nonneg
    exact le_add_of_nonneg_left hC.le

end TiltedIsing.Impl.RG
