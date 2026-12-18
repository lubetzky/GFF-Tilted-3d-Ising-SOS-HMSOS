-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMemory
import Mathlib.Tactic

/-! # Short memory after causal reference normalization

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. Coordinate bounds for the prescribed readouts pass
through the actual causal scalar substitution. The scalar at shell
\(k\) is computed before the quartic coordinate at shell \(k\) is read,
which gives the one-step delay in the feedback convolution.
-/

public section

namespace TiltedIsing.Impl.RG

open Set Metric

/-- The prescribed reference readouts on a common complex polydisc.
The quartic derivative removes one endpoint activity. A scalar
derivative preserves the activity order of the corresponding readout.
These are the bounds before scalar feedback in the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. -/
structure CoefficientRgPrescribedReferenceMarkBounds
    (D : AdaptedInfraredCutoffData) (e R a A E B : ℝ) : Prop where
  scalarAnalytic : ∀ j, AnalyticOnNhd ℂ (criticalComplexPrefixScalar D j)
    (ball 0 (4 * e) ×ˢ ball 0 R)
  betaAnalytic : ∀ j, AnalyticOnNhd ℂ (coefficientRgPrescribedReferencePrefixBeta D j)
    (ball 0 (4 * e) ×ˢ ball 0 R)
  scalarQuarticMark : ∀ j v, v ∈ ball 0 (4 * e) ×ˢ ball 0 R →
    ∀ k : Fin (j + 1),
      ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (Pi.single k 1, 0)‖ ≤
        (A * e) * a ^ (j - k.val)
  scalarRatioMark : ∀ j v, v ∈ ball 0 (4 * e) ×ˢ ball 0 R →
    ∀ k : Fin (j + 1),
      ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (0, Pi.single k 1)‖ ≤
        (E * e ^ 2) * a ^ (j - k.val)
  betaQuarticMark : ∀ j v, v ∈ ball 0 (4 * e) ×ˢ ball 0 R →
    ∀ k : Fin (j + 1),
      ‖fderiv ℂ (coefficientRgPrescribedReferencePrefixBeta D j) v
        (Pi.single k 1, 0)‖ ≤ (B * e) * a ^ (j - k.val)
  betaRatioMark : ∀ j v, v ∈ ball 0 (4 * e) ×ˢ ball 0 R →
    ∀ k : Fin (j + 1),
      ‖fderiv ℂ (coefficientRgPrescribedReferencePrefixBeta D j) v
        (0, Pi.single k 1)‖ ≤ (B * e) * a ^ (j - k.val)

/-- The scalar before scale `j` uses only quartic coordinates
strictly before `j`. -/
private theorem scalarHistory_congr
    (D : AdaptedInfraredCutoffData) {l l' : ℕ → ℂ} (j : ℕ)
    (h : ∀ k < j, l k = l' k) :
    criticalComplexScalarHistory D l j = criticalComplexScalarHistory D l' j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [criticalComplexScalarHistory, criticalComplexScalarHistory]
    | succ n =>
      rw [criticalComplexScalarHistory_succ_eq_prefix, criticalComplexScalarHistory_succ_eq_prefix]
      congr 1
      exact Prod.ext (funext fun k => h k k.isLt) (funext fun k =>
        ih k k.isLt fun i hi => h i (hi.trans k.isLt))

/-- A scale-relative sum drops the scalar coordinates before the
marked quartic has entered the recursion. -/
private theorem scalarFeedback_sum_eq
    (a : ℝ) (d : ℕ → ℝ) (k n : ℕ) (hd : ∀ i ≤ k, d i = 0) :
    (∑ i : Fin (k + n + 1), a ^ (k + n - i.val) * d i.val) =
      ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * d (k + i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => a ^ (k + n - i) * d i),
    show k + n + 1 = (k + 1) + n by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range (k + 1), a ^ (k + n - i) * d i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_zero]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + n - (k + 1 + i) = n - 1 - i by omega,
    show k + 1 + i = k + i + 1 by omega]

/-- Analyticity and prescribed short memory give the analytic and
marked fields for the actual causal reference beta. All constants
precede the terminal shell. The factor `b⁻¹` is the single-scale delay
of the scalar crossing (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgComplexReferencePrefixBeta_analytic_mark_of_prescribed
    (D : AdaptedInfraredCutoffData) {e R a b A E B : ℝ}
    (he : 0 < e) (hR : 0 < R) (ha : 0 ≤ a) (hab : a < b)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hsmall : (E * e ^ 2) * (1 - a / b)⁻¹ ≤ b / 2)
    (hz : ∀ l : ℕ → ℂ, (∀ k, ‖l k‖ < 4 * e) →
      ∀ k, ‖criticalComplexScalarHistory D l k‖ < R)
    (h : CoefficientRgPrescribedReferenceMarkBounds D e R a A E B) :
    (∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e))) ∧
    ∀ j (v : Fin (j + 1) → ℂ), ‖v‖ < 4 * e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
        (B + 2 * B * A * e * (1 - a / b)⁻¹ / b) * b ^ (j - k.val) * e := by
  have h4e : 0 < 4 * e := by positivity
  have hb : 0 < b := ha.trans_lt hab
  have hgap : 0 ≤ (1 - a / b)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (div_le_one_of_le₀ hab.le hb.le))
  have hAna := coefficientRgComplexReferencePrefixBeta_analytic_of_prescribed D h4e hR hz
    h.scalarAnalytic h.betaAnalytic
  refine ⟨hAna, ?_⟩
  intro j v hv k
  let L (t : ℂ) (i : ℕ) := criticalExtendComplexPrefix (v + t • Pi.single k 1) i
  let Z (t : ℂ) := criticalComplexScalarHistory D (L t)
  let q (n : ℕ) (i : Fin (n + 1)) : ℂ := if i.val = k.val then 1 else 0
  let d (n : ℕ) := deriv (fun t => Z t n) 0
  let u (n : ℕ) (t : ℂ) : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
    (fun i => L t i, fun i => Z t i)
  have hL (i : ℕ) : L 0 i = criticalExtendComplexPrefix v i := by simp [L]
  have hdom (n : ℕ) : u n 0 ∈ ball 0 (4 * e) ×ˢ ball 0 R := by
    have hLv (i : ℕ) : ‖L 0 i‖ < 4 * e := by
      rw [hL]
      by_cases hi : i < j + 1
      · rw [criticalExtendComplexPrefix, dite_eq_left hi]
        exact (norm_le_pi_norm v ⟨i, hi⟩).trans_lt hv
      · simpa [criticalExtendComplexPrefix, hi] using h4e
    exact ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff h4e).mpr fun i => hLv i),
      mem_ball_zero_iff.mpr ((pi_norm_lt_iff hR).mpr fun i => hz (L 0) hLv i)⟩
  have hLpath (t : ℂ) (i : ℕ) : L t i =
      criticalExtendComplexPrefix v i + t * (if i = k.val then 1 else 0) := by
    by_cases hi : i < j + 1
    · simp only [L, criticalExtendComplexPrefix, dite_eq_left hi, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      simp only [Fin.ext_iff]
    · have hn : i ≠ k.val := fun e => hi (e ▸ k.isLt)
      simp only [L, criticalExtendComplexPrefix, dite_eq_right hi, ite_eq_right hn, mul_zero, add_zero]
  have hql (n : ℕ) (i : Fin (n + 1)) : HasDerivAt (fun t => L t i) (q n i) 0 := by
    simp only [hLpath, q]
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const
      (if i.val = k.val then (1 : ℂ) else 0)).const_add (criticalExtendComplexPrefix v i))
  have hd (i : ℕ) : HasDerivAt (fun t => Z t i) (d i) 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero =>
        have hzero : HasDerivAt (fun t => Z t 0) 0 0 := by
          simpa only [Z, criticalComplexScalarHistory] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
        have hvalue : d 0 = 0 := hzero.deriv
        rwa [hvalue]
      | succ n =>
        have hs := criticalComplexScalarHistory_hasDerivAt_succ_of_prefix D L n 0
          (q n) (fun i => d i)
          (fderiv ℂ (criticalComplexPrefixScalar D n) (u n 0))
          (h.scalarAnalytic n (u n 0) (hdom n)).differentiableAt.hasFDerivAt
          (hql n) (fun i => ih i i.isLt)
        have heq : d (n + 1) = _ := hs.deriv
        rw [heq]
        exact hs
  have hd0 (i : ℕ) (hi : i ≤ k.val) : d i = 0 := by
    have hconst : (fun t => Z t i) = fun _ => Z 0 i := by
      funext t
      apply scalarHistory_congr
      intro l hl
      rw [hLpath, hL, ite_eq_right (by omega), mul_zero, add_zero]
    simp [d, hconst]
  have hq (n : ℕ) (hn : k.val ≤ n) :
      q n = Pi.single ⟨k.val, Nat.lt_succ_of_le hn⟩ 1 := by
    funext i
    simp only [q, Pi.single_apply, ← Fin.val_inj]
  have hstep (n : ℕ) :
      ‖d (k.val + n + 1)‖ ≤ (A * e) * a ^ n +
        (E * e ^ 2) * ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * ‖d (k.val + i + 1)‖ := by
    let m := k.val + n
    let l : Fin (m + 1) := ⟨k.val, by dsimp [m]; omega⟩
    let M := fderiv ℂ (criticalComplexPrefixScalar D m) (u m 0)
    have hs := criticalComplexScalarHistory_hasDerivAt_succ_of_prefix D L m 0
      (q m) (fun i => d i) M
      (h.scalarAnalytic m (u m 0) (hdom m)).differentiableAt.hasFDerivAt
      (hql m) (fun i => hd i)
    have hdm : d (m + 1) = M (Pi.single l 1, fun i => d i) := by
      change deriv (fun t => Z t (m + 1)) 0 = _
      rw [hs.deriv, hq m (by dsimp [m]; omega)]
    have hh := criticalComplexPrefixScalar_mark_norm_le_of_coordinate_bounds l (fun i => d i)
      M ((A * e) * a ^ n) (fun i => (E * e ^ 2) * a ^ (m - i.val))
      (by simpa [M, l, m] using h.scalarQuarticMark m (u m 0) (hdom m) l)
      (h.scalarRatioMark m (u m 0) (hdom m))
    rw [← hdm] at hh
    simp_rw [mul_assoc (E * e ^ 2)] at hh
    rw [← Finset.mul_sum] at hh
    rw [scalarFeedback_sum_eq a (fun i => ‖d i‖) k.val n
      (fun i hi => by rw [hd0 i hi, norm_zero])] at hh
    exact hh
  have hdle (n : ℕ) : ‖d (k.val + n + 1)‖ ≤ 2 * (A * e) * b ^ n :=
    criticalReferenceCausalMemory_le_of_recurrence (fun n => ‖d (k.val + n + 1)‖)
      ha hb hab (mul_nonneg hA he.le) (mul_nonneg hE (sq_nonneg e)) hsmall hstep n
  let m := j - k.val
  have hj : k.val + m = j := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  have hsum :
      (∑ i ∈ Finset.range m, a ^ (m - 1 - i) * ‖d (k.val + i + 1)‖) ≤
        (2 * (A * e)) * ((1 - a / b)⁻¹ * b ^ m / b) := by
    cases m with
    | zero => simp; positivity
    | succ n =>
      calc
        _ ≤ (2 * (A * e)) * ∑ i ∈ Finset.range (n + 1), a ^ (n - i) * b ^ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          rw [Nat.add_sub_cancel]
          calc
            _ ≤ a ^ (n - i) * (2 * (A * e) * b ^ i) :=
              mul_le_mul_of_nonneg_left (hdle i) (pow_nonneg ha _)
            _ = _ := by ring
        _ ≤ (2 * (A * e)) * ((1 - a / b)⁻¹ * b ^ n) :=
          mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le ha hb hab n) (by positivity)
        _ = _ := by rw [pow_succ, ← mul_assoc ((1 - a / b)⁻¹), mul_div_cancel_right₀ _ hb.ne']
  let N := fderiv ℂ (coefficientRgPrescribedReferencePrefixBeta D j) (u j 0)
  have hpath : HasDerivAt (coefficientRgComplexReferencePrefixBeta D j ∘
      fun t : ℂ => v + t • Pi.single k 1) (N (Pi.single k 1, fun i => d i)) 0 := by
    have hdir : q j = Pi.single k 1 := hq j (Nat.le_of_lt_succ k.isLt)
    have hu : HasDerivAt (u j) (Pi.single k 1, fun i => d i) 0 := by
      rw [← hdir]
      exact (hasDerivAt_pi.mpr (hql j)).prodMk (hasDerivAt_pi.mpr fun i => hd i)
    have hh := (h.betaAnalytic j (u j 0) (hdom j)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hu
    have heq : coefficientRgComplexReferencePrefixBeta D j ∘ (fun t : ℂ => v + t • Pi.single k 1) =
        coefficientRgPrescribedReferencePrefixBeta D j ∘ u j := by
      funext t
      have hp : (fun i : Fin (j + 1) => L t i) = v + t • Pi.single k 1 := by
        funext i
        simp only [L, criticalExtendComplexPrefix, dite_eq_left i.isLt]
      change coefficientRgComplexReferencePrefixBeta D j (v + t • Pi.single k 1) =
        coefficientRgPrescribedReferencePrefixBeta D j (fun i => L t i, fun i => Z t i)
      rw [hp]
      exact coefficientRgComplexReferencePrefixBeta_eq_prescribed D j (v + t • Pi.single k 1)
    rw [heq]
    exact hh
  have hline : HasDerivAt (fun t : ℂ => v + t • Pi.single k 1) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single k (1 : ℂ))).const_add v
  have hF : HasFDerivAt (coefficientRgComplexReferencePrefixBeta D j)
      (fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v)
      ((fun t : ℂ => v + t • Pi.single k 1) 0) := by
    simpa only [zero_smul, add_zero] using
      (hAna j v (mem_ball_zero_iff.mpr hv)).differentiableAt.hasFDerivAt
  have hpath' := hF.comp_hasDerivAt 0 hline
  have hderiv : fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1) =
      N (Pi.single k 1, fun i => d i) := by
    have heq := hpath'.unique hpath
    simpa using heq
  rw [hderiv]
  have hnorm := criticalComplexPrefixScalar_mark_norm_le_of_coordinate_bounds k (fun i => d i)
    N ((B * e) * a ^ m) (fun i => (B * e) * a ^ (j - i.val))
    (h.betaQuarticMark j (u j 0) (hdom j) k) (h.betaRatioMark j (u j 0) (hdom j))
  simp_rw [mul_assoc (B * e)] at hnorm
  rw [← Finset.mul_sum] at hnorm
  have hshift :
      (∑ i : Fin (j + 1), a ^ (j - i.val) * ‖d i.val‖) =
        ∑ i ∈ Finset.range m, a ^ (m - 1 - i) * ‖d (k.val + i + 1)‖ := by
    have hh := scalarFeedback_sum_eq a (fun i => ‖d i‖) k.val m
      (fun i hi => by rw [hd0 i hi, norm_zero])
    rwa [hj] at hh
  rw [hshift] at hnorm
  calc
    _ ≤ (B * e) * a ^ m +
        (B * e) * ((2 * (A * e)) * ((1 - a / b)⁻¹ * b ^ m / b)) := by
      exact hnorm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity)))
    _ ≤ (B * e) * b ^ m +
        (B * e) * ((2 * (A * e)) * ((1 - a / b)⁻¹ * b ^ m / b)) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha hab.le m) (mul_nonneg hB he.le)) le_rfl
    _ = _ := by rw [show j - k.val = m from rfl]; ring

end TiltedIsing.Impl.RG
