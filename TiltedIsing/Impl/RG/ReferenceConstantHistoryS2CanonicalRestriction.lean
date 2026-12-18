-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrefixRestriction
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgCausalTwoHistoryReadout
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # The real restriction of the canonical causal reference beta -/

public section

namespace TiltedIsing.Impl.RG

private theorem canonicalReferenceRatio_step
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    R.z (j + 1) = criticalReferenceScalarReadout D j
      (criticalCanonicalReferenceUnrescaled D l R.z j) := by
  intro R
  have hext (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => u i.val) k = u k :=
    dite_eq_left (Nat.lt_succ_of_le hk)
  rw [(R.step j).1]
  exact congrArg (criticalReferenceScalarReadout D j)
    (criticalCanonicalReferenceUnrescaled_congr_prefix D j (hext l) (hext R.z))

/-- The real beta through shell j depends only on the incoming quartics
through j. The scalar at the outgoing shell is computed from that prefix
(§5.4.1 [`sec:infrared-scales`]). -/
theorem normalizedPureReferenceBeta_congr_quarticPrefix
    (D : AdaptedInfraredCutoffData) {l l' : ℕ → ℝ} (j : ℕ)
    (hl : ∀ k ≤ j, l k = l' k) :
    normalizedPureReferenceBeta D l j = normalizedPureReferenceBeta D l' j := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l')
  have h (k : ℕ) (hk : k ≤ j + 1) : R.z k = S.z k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [R.z_zero, S.z_zero]
      | succ n =>
        rw [canonicalReferenceRatio_step D l n, canonicalReferenceRatio_step D l' n]
        have hn : n ≤ j := Nat.le_of_succ_le_succ hk
        exact congrArg (criticalReferenceScalarReadout D n)
          (criticalCanonicalReferenceUnrescaled_congr_prefix D n
            (fun i hi => hl i (hi.trans hn))
            (fun i hi => ih i (Nat.lt_succ_of_le hi) (hi.trans (hn.trans (Nat.le_succ j)))))
  change ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + R.z (j + 1)) ^ 2 - l j =
    ((criticalCanonicalReferenceUnrescaled D l' S.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + S.z (j + 1)) ^ 2 - l' j
  rw [h (j + 1) le_rfl, criticalCanonicalReferenceUnrescaled_congr_prefix D j hl
    (fun k hk => h k (hk.trans (Nat.le_succ _))), hl j le_rfl]

/-- The complex causal ratios on a real quartic history are the real 
ratios when the complex kinetic jet is a common scalar and all outgoing
ratios are nonzero. The induction compares the two sampled recursions
on their actual incoming prefixes (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem criticalComplexScalarHistory_eq_canonical_of_commonSlope
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ)
    (hslope : CoefficientRgComplexReferenceSlopeAt D
      (criticalComplexPureHistory (fun k => (l k : ℂ))))
    (hζ : ∀ j, 1 + criticalComplexScalarHistory D (fun k => (l k : ℂ)) (j + 1) ≠ 0) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    ∀ k, criticalComplexScalarHistory D (fun k => (l k : ℂ)) k = (R.z k : ℂ) := by
  intro R k
  let L : ℕ → ℂ := fun k => l k
  let z := criticalComplexScalarHistory D L
  change z k = (R.z k : ℂ)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp only [z, criticalComplexScalarHistory, R.z_zero, Complex.ofReal_zero]
    | succ j =>
      let Q := criticalCanonicalReferenceUnrescaled D l R.z j
      let a := linearDispersion D.shell 0 (jetMomentumBasis 0)
      have hQ : criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory L)
          (JetKernel.zero D.shell.p) z true j = Q :=
        (criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory L)
          (JetKernel.zero D.shell.p) true j (fun i hi => ih i (Nat.lt_succ_of_le hi))).trans
          (coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero j)
      have hstep := criticalComplexScalarHistory_step D L j
      change z (j + 1) = _ at hstep
      change z (j + 1) = ((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory L)
        (JetKernel.zero D.shell.p) z true j).localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
        a at hstep
      rw [hQ] at hstep
      have hjet (w : Fin 2) : (Q.localReadout (infraredScale D.shell (j + 1))).slope w 0 =
          z (j + 1) * linearDispersion D.shell w (jetMomentumBasis 0) := by
        have h := coefficientRgComplexReferenceUnrescaled_slope_eq_of_referenceSlope hslope j (hζ j) w 0
        change ((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory L)
          (JetKernel.zero D.shell.p) z true j).localReadout (infraredScale D.shell (j + 1))).slope w 0 =
          _ at h
        rwa [hQ] at h
      have hi := coefficientRgReferenceScalar_im_eq_zero_of_commonSlope D l R.z j
        ⟨z (j + 1), hjet⟩
      change (((Q.localReadout (infraredScale D.shell (j + 1))).slope 0 0 / a).im) = 0 at hi
      rw [← hstep] at hi
      have hr : (z (j + 1)).re = R.z (j + 1) := by
        rw [hstep, canonicalReferenceRatio_step D l j]
        rfl
      exact Complex.ext hr (by simpa only [Complex.ofReal_im] using hi)

/-- The physical sampled beta is the real restriction of the complex
causal beta on the same prefix (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem normalizedPureReferenceBeta_eq_re_complexPrefix_of_commonSlope
    (D : AdaptedInfraredCutoffData) (j : ℕ) (v : Fin (j + 1) → ℝ) :
    let l := criticalExtendPrefix v
    let L : ℕ → ℂ := fun k => l k
    CoefficientRgComplexReferenceSlopeAt D (criticalComplexPureHistory L) →
    (∀ k, 1 + criticalComplexScalarHistory D L (k + 1) ≠ 0) →
    normalizedPureReferenceBeta D l j =
      (coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ))).re := by
  intro l L hslope hζ
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  let z := criticalComplexScalarHistory D L
  have hL : criticalExtendComplexPrefix (fun i => (v i : ℂ)) = L := by
    funext k
    by_cases hk : k < j + 1
    · simp only [criticalExtendComplexPrefix, L, l, criticalExtendPrefix, dite_eq_left hk]
    · simp only [criticalExtendComplexPrefix, L, l, criticalExtendPrefix, dite_eq_right hk,
        Complex.ofReal_zero]
  have hz : z = fun k => (R.z k : ℂ) := funext
    (criticalComplexScalarHistory_eq_canonical_of_commonSlope D l hslope hζ)
  rw [coefficientRgComplexReferencePrefixBeta_eq_output, hL]
  change ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + R.z (j + 1)) ^ 2 - l j =
    ((criticalComplexOutputReadout D (criticalComplexPureHistory L)
      (JetKernel.zero D.shell.p) z true j).2.2 - (l j : ℂ)).re
  unfold criticalComplexOutputReadout
  rw [hz, coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero,
    JetKernel.localReadout_normalize]
  change _ = (((1 + (R.z (j + 1) : ℂ))⁻¹ ^ 2) *
    ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic - (l j : ℂ)).re
  rw [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [div_eq_mul_inv, inv_pow, mul_comm]

end TiltedIsing.Impl.RG
