-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceQuarticReadout
import Mathlib.Tactic

/-! # Quartic marks on the finite reference polydisc

Combine the terminal Cauchy estimate with propagation from the marked
shell. The only analytic input concerns the actual prescribed readouts
on the surrounding polydisc (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Metric Set

private theorem referencePrefix_update
    {j : ℕ} (v : Fin (j + 1) → ℂ) (k : Fin (j + 1)) (u : ℂ) :
    criticalExtendComplexPrefix (Function.update v k u) =
      Function.update (criticalExtendComplexPrefix v) k.val u := by
  funext h
  by_cases hk : h = k.val
  · subst h
    simp only [criticalExtendComplexPrefix, dite_eq_left k.isLt, Fin.eta, Function.update_self]
  · rw [Function.update_of_ne hk]
    by_cases hj : h < j + 1
    · have hne : (⟨h, hj⟩ : Fin (j + 1)) ≠ k := fun he => hk (congrArg Fin.val he)
      simp only [criticalExtendComplexPrefix, dite_eq_left hj, Function.update_of_ne hne]
    · simp only [criticalExtendComplexPrefix, dite_eq_right hj]

private theorem referencePrefix_update_hasDerivAt
    {j : ℕ} (v : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) (k : Fin (j + 1)) :
    HasDerivAt (fun u => (Function.update v.1 k u, v.2)) (Pi.single k 1, 0) (v.1 k) := by
  refine (hasDerivAt_pi.mpr fun i => ?_).prodMk (hasDerivAt_const _ _)
  by_cases hi : i = k
  · subst i
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id _
  · simpa only [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using
      hasDerivAt_const (v.1 k) (v.1 i)

set_option backward.isDefEq.respectTransparency false in
/-- Both quartic-coordinate inequalities of
`CoefficientRgPrescribedReferenceMarkBounds` follow from analyticity
of the prescribed readouts on the larger ball and common shell control.
In particular the uniform constant precedes the terminal prefix. -/
theorem coefficientRgPrescribedReferenceQuarticMarks_le_of_analytic_and_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (e : ℝ),
        0 < e → e ≤ e₀ → m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ h ≤ j, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true h))
          C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
        AnalyticOnNhd ℂ (criticalComplexPrefixScalar D j) (ball 0 (3 * e) ×ˢ ball 0 (1 / 96)) →
        AnalyticOnNhd ℂ (coefficientRgPrescribedReferencePrefixBeta D j)
          (ball 0 (3 * e) ×ˢ ball 0 (1 / 96)) →
        ∀ (v : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)),
          ‖v.1‖ ≤ e → ‖v.2‖ ≤ C.ε₀ → ∀ k : Fin (j + 1),
            ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (Pi.single k 1, 0)‖ ≤
              (A * e) * jetFlowDecay ^ (j - k.val) ∧
            ‖fderiv ℂ (coefficientRgPrescribedReferencePrefixBeta D j) v (Pi.single k 1, 0)‖ ≤
              (A * e) * jetFlowDecay ^ (j - k.val) := by
  obtain ⟨r, B, hr, hB, hterminal⟩ :=
    coefficientRgPrescribedReferenceMarks_le_of_analytic_and_shellControl C bounds hm
  obtain ⟨s, M, hs, hM, hearlier⟩ :=
    coefficientRgReferenceNonterminalQuartic_marks_le_of_shellControl C bounds hm
  have hdecay : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  let A := max B (M / jetFlowDecay)
  refine ⟨min (r / 2) s, A, lt_min (half_pos hr) hs, hB.trans_le (le_max_left _ _), ?_⟩
  intro D j e he he₀ hlin S hSa hBa v hl hz k
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  have hz' := hz.trans hrad
  by_cases hk : k.val = j
  · have her : 2 * e ≤ r := by linarith [he₀.trans (min_le_left _ _)]
    have hS := (hterminal D j e he her hlin S _ (Or.inl rfl) hSa v hl hz' k).1
    have hB := (hterminal D j e he her hlin S _ (Or.inr rfl) hBa v hl hz' k).1
    simp only [hk, Nat.sub_self, pow_zero, mul_one]
    exact ⟨hS.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le),
      hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)⟩
  let n := j - (k.val + 1)
  have hj : k.val + 1 + n = j := by dsimp [n]; omega
  let l := criticalExtendComplexPrefix v.1
  let z := criticalExtendComplexPrefix v.2
  have hL (i : ℕ) (hi : i ≤ j) : ‖l i‖ ≤ e := by
    simpa only [l, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hi)] using
      (norm_le_pi_norm v.1 (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1))).trans hl
  have hZ (i : ℕ) : ‖z i‖ ≤ C.ε₀ := by
    by_cases hi : i < j + 1
    · simpa only [z, criticalExtendComplexPrefix, dite_eq_left hi] using
        (norm_le_pi_norm v.2 (⟨i, hi⟩ : Fin (j + 1))).trans hz
    · simpa only [z, criticalExtendComplexPrefix, dite_eq_right hi, norm_zero] using C.epsilon_pos.le
  have hS (i : ℕ) (hi : i ≤ j) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ) := by
    have heq : criticalComplexShells D z true i = criticalComplexShells D (fun _ => z i) true i := by
      funext w q
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [heq]
    exact S (z i) (((hZ i).trans hrad).trans (by norm_num)) i hi
  obtain ⟨dS, dB, hdS, hdB, hSn, hBn⟩ := hearlier D l z k.val n e he
    (he₀.trans (min_le_right _ _)) hlin (fun i hi _ => hL i (hi.trans_eq hj)) (fun i _ => hZ i)
    (fun i hi => hS i (hi.trans_eq hj)) (v.1 k) ((norm_le_pi_norm v.1 k).trans hl)
  let p (u : ℂ) := (Function.update v.1 k u, v.2)
  have hp := referencePrefix_update_hasDerivAt v k
  have hval : p (v.1 k) = v := by simp [p]
  have hv : v ∈ ball 0 (3 * e) ×ˢ ball 0 (1 / 96) :=
    ⟨mem_ball_zero_iff.mpr (hl.trans_lt (by linarith)), mem_ball_zero_iff.mpr (hz'.trans_lt (by norm_num))⟩
  have hderiv {f : ((Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) → ℂ}
      (ha : AnalyticAt ℂ f v) :
      HasDerivAt (f ∘ p) (fderiv ℂ f v (Pi.single k 1, 0)) (v.1 k) := by
    have hf : HasFDerivAt f (fderiv ℂ f v) (p (v.1 k)) := by
      rw [hval]
      exact ha.differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt _ hp
  have hdS' : HasDerivAt (criticalComplexPrefixScalar D j ∘ p) dS (v.1 k) := by
    convert hdS using 1
    funext u
    simp only [Function.comp_apply, criticalComplexPrefixScalar, p, referencePrefix_update, l, z, hj]
  have hdB' : HasDerivAt (coefficientRgPrescribedReferencePrefixBeta D j ∘ p) dB (v.1 k) := by
    convert hdB using 1
    funext u
    simp only [Function.comp_apply, coefficientRgPrescribedReferencePrefixBeta, p, referencePrefix_update, l, z, hj]
  rw [(hderiv (hSa v hv)).unique hdS', (hderiv (hBa v hv)).unique hdB']
  have hdec : M * jetFlowDecay ^ n * e ≤ (A * e) * jetFlowDecay ^ (j - k.val) := by
    rw [show j - k.val = n + 1 by omega, pow_succ]
    calc
      _ = ((M / jetFlowDecay) * e) * (jetFlowDecay ^ n * jetFlowDecay) := by
        field_simp [hdecay.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le) (by positivity)
  exact ⟨hSn.trans hdec, hBn.trans hdec⟩

end TiltedIsing.Impl.RG
