-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrefixRestriction
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Analyticity through the finite causal scalar recursion -/

public section

namespace TiltedIsing.Impl.RG

open Set Metric

/-- Prescribed reference beta before causal substitution, as a function
of the finite quartic and scalar coordinates through shell `j`. -/
@[expose] noncomputable def coefficientRgPrescribedReferencePrefixBeta
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (v : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) : ℂ :=
  criticalComplexPrescribedReferenceBeta D (criticalExtendComplexPrefix v.1)
    (criticalExtendComplexPrefix v.2) j

/-- Substituting the scalar history through the current shell is
sufficient for the terminal beta. The outgoing scalar is computed by
the prescribed functional itself (§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferencePrefixBeta_eq_prescribed
    (D : AdaptedInfraredCutoffData) (j : ℕ) (v : Fin (j + 1) → ℂ) :
    coefficientRgComplexReferencePrefixBeta D j v =
      coefficientRgPrescribedReferencePrefixBeta D j
        (v, fun k => criticalComplexScalarHistory D (criticalExtendComplexPrefix v) k) := by
  let l := criticalExtendComplexPrefix v
  let z := criticalComplexScalarHistory D l
  have h := criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p) (z := z)
    (z' := criticalExtendComplexPrefix (fun k : Fin (j + 1) => z k)) true j
    (fun k hk => by simp [criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])
  change criticalComplexPrescribedReferenceBeta D l z j =
    criticalComplexPrescribedReferenceBeta D l (criticalExtendComplexPrefix (fun k : Fin (j + 1) => z k)) j
  simp only [criticalComplexPrescribedReferenceBeta, criticalComplexPrescribedQuartic,
    criticalComplexPrescribedScalar, h]

/-- Analyticity of the prescribed readouts on common quartic and scalar
balls passes through the finite causal recursion. The radii are the
same at every prefix. The bound keeping the scalar inside its ball
can be supplied by the uniform quadratic estimate
(Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgComplexReferencePrefixBeta_analytic_of_prescribed
    (D : AdaptedInfraredCutoffData) {e b : ℝ} (he : 0 < e) (hb : 0 < b)
    (hz : ∀ l : ℕ → ℂ, (∀ k, ‖l k‖ < e) → ∀ k, ‖criticalComplexScalarHistory D l k‖ < b)
    (hscalar : ∀ n, AnalyticOnNhd ℂ (criticalComplexPrefixScalar D n)
      (ball 0 e ×ˢ ball 0 b))
    (hbeta : ∀ n, AnalyticOnNhd ℂ (coefficientRgPrescribedReferencePrefixBeta D n)
      (ball 0 e ×ˢ ball 0 b)) :
    ∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 e) := by
  intro j v hv
  let l := fun u : Fin (j + 1) → ℂ => criticalExtendComplexPrefix u
  let z := fun (u : Fin (j + 1) → ℂ) n => criticalComplexScalarHistory D (l u) n
  have hl (k : ℕ) : ‖l v k‖ < e := by
    by_cases hk : k < j + 1
    · simp only [l, criticalExtendComplexPrefix, dite_eq_left hk]
      exact (norm_le_pi_norm v ⟨k, hk⟩).trans_lt (mem_ball_zero_iff.mp hv)
    · simp only [l, criticalExtendComplexPrefix, dite_eq_right hk, norm_zero]
      exact he
  have hlAna (k : ℕ) : AnalyticAt ℂ (fun u => l u k) v := by
    by_cases hk : k < j + 1
    · simp only [l, criticalExtendComplexPrefix, dite_eq_left hk]
      exact (ContinuousLinearMap.proj ⟨k, hk⟩ :
        (Fin (j + 1) → ℂ) →L[ℂ] ℂ).analyticAt _
    · simpa only [l, criticalExtendComplexPrefix, dite_eq_right hk] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : Fin (j + 1) → ℂ => (0 : ℂ)) v)
  have hpair (n : ℕ) :
      (fun k : Fin (n + 1) => l v k, fun k : Fin (n + 1) => z v k) ∈
        ball 0 e ×ˢ ball 0 b := by
    constructor
    · exact mem_ball_zero_iff.mpr ((pi_norm_lt_iff he).mpr fun k => hl k)
    · exact mem_ball_zero_iff.mpr ((pi_norm_lt_iff hb).mpr fun k => hz (l v) hl k)
  have hzAna (k : ℕ) : AnalyticAt ℂ (fun u => z u k) v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        simpa only [z, criticalComplexScalarHistory] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : Fin (j + 1) → ℂ => (0 : ℂ)) v)
      | succ n =>
        let g (u : Fin (j + 1) → ℂ) :=
          (fun k : Fin (n + 1) => l u k, fun k : Fin (n + 1) => z u k)
        have hg : AnalyticAt ℂ g v :=
          (analyticAt_pi_iff.mpr fun k : Fin (n + 1) => hlAna k).prod
            (analyticAt_pi_iff.mpr fun k : Fin (n + 1) => ih k k.isLt)
        have ha := (hscalar n (g v) (hpair n)).comp hg
        have hs : (fun u => z u (n + 1)) = criticalComplexPrefixScalar D n ∘ g := by
          funext u
          exact criticalComplexScalarHistory_succ_eq_prefix D (l u) n
        rw [hs]
        exact ha
  let g (u : Fin (j + 1) → ℂ) := (u, fun k : Fin (j + 1) => z u k)
  have hg : AnalyticAt ℂ g v := analyticAt_id.prod
    (analyticAt_pi_iff.mpr fun k : Fin (j + 1) => hzAna k)
  have hdom : g v ∈ ball 0 e ×ˢ ball 0 b :=
    ⟨hv, mem_ball_zero_iff.mpr ((pi_norm_lt_iff hb).mpr fun k => hz (l v) hl k)⟩
  have heq : coefficientRgComplexReferencePrefixBeta D j =
      coefficientRgPrescribedReferencePrefixBeta D j ∘ g :=
    funext (coefficientRgComplexReferencePrefixBeta_eq_prescribed D j)
  rw [heq]
  exact (hbeta j (g v) hdom).comp hg

end TiltedIsing.Impl.RG
