-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import Mathlib.Tactic

/-! # Uniform radius for reference scalar feedback

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. On small complex quartic histories the actual causal
scalar stays inside the common prescribed-history ball. Its estimate
does not require any bound on quartic increments.
-/

public section

namespace TiltedIsing.Impl.RG

/-- A prescribed scalar ball of positive radius at most `1 / 96`
contains the actual causal scalar ratios on a common activity ball.
The activity radius depends on the prescribed radius and the uniform
shell and linear-jet constants. -/
theorem coefficientRgReferenceScalarHistory_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : b ≤ 1 / 96) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (e : ℝ),
        0 ≤ e → e ≤ e₀ → m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ k, ‖l k‖ ≤ e) →
        (∀ u : ℂ, ‖u‖ ≤ b → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        ∀ k, ‖criticalComplexScalarHistory D l k‖ ≤ A * e ^ 2 ∧
          ‖criticalComplexScalarHistory D l k‖ < b := by
  obtain ⟨r, A, hr, hA, hread⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  refine ⟨min r (min 1 (b / (2 * A))), A,
    lt_min hr (lt_min zero_lt_one (div_pos hb (by positivity))), hA, ?_⟩
  intro D l e he he₀ hlin hl hS k
  have he₁ : e ≤ 1 := (he₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hAe : A * e ^ 2 < b := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp
      ((he₀.trans (min_le_right _ _)).trans (min_le_right _ _))
    have hsq : e ^ 2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he₁)]
    exact (mul_le_mul_of_nonneg_left hsq hA.le).trans_lt (by nlinarith)
  let z := criticalComplexScalarHistory D l
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      change ‖z 0‖ ≤ A * e ^ 2 ∧ ‖z 0‖ < b
      simp only [z, criticalComplexScalarHistory, norm_zero]
      exact ⟨mul_nonneg hA.le (sq_nonneg _), hb⟩
    | succ j =>
      have hZ (i : ℕ) (hi : i ≤ j) : ‖z i‖ < b :=
        (ih i (Nat.lt_succ_of_le hi)).2
      have hG (i : ℕ) (hi : i ≤ j) : Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true i))
          C.κ (infraredScale D.shell i) C.c₁ C.cΓ) := by
        have heq : criticalComplexShells D z true i = criticalComplexShells D (fun _ => z i) true i := by
          funext w q
          rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
        rw [heq]
        exact hS (z i) (hZ i hi).le i
      have hscalar := (hread D l z j e he (he₀.trans (min_le_left _ _)) hlin
        (fun i _ => hl i) (fun i hi => (hZ i hi).le.trans hb') hG).1.1
      change ‖z (j + 1)‖ ≤ A * e ^ 2 ∧ ‖z (j + 1)‖ < b
      rw [show z (j + 1) = criticalComplexPrescribedScalar D l z j from
        criticalComplexScalarHistory_eq_prescribedScalar D l j]
      exact ⟨hscalar, hscalar.trans_lt hAe⟩

end TiltedIsing.Impl.RG
