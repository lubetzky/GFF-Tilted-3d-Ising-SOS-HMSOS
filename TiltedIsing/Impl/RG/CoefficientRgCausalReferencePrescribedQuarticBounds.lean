-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceQuarticPrefix
import Mathlib.Tactic

/-! # Quartic coordinate bounds with joint analyticity discharged -/

public section

namespace TiltedIsing.Impl.RG

open Metric Set

/-- One choice of constants gives both prescribed quartic mark fields
in the proof of Lemma 5.22 [`lem:reference-history-derivatives`] on the same chart as the analytic fields. The
joint analyticity is obtained from the exact prescribed readouts. -/
theorem coefficientRgPrescribedReferenceQuarticMarks_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ e₀ →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        ∀ j (v : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)),
          v ∈ ball 0 (4 * e) ×ˢ ball 0 C.ε₀ → ∀ k : Fin (j + 1),
            ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (Pi.single k 1, 0)‖ ≤
              (A * e) * jetFlowDecay ^ (j - k.val) ∧
            ‖fderiv ℂ (coefficientRgPrescribedReferencePrefixBeta D j) v (Pi.single k 1, 0)‖ ≤
              (A * e) * jetFlowDecay ^ (j - k.val) := by
  obtain ⟨r, hr, hAna⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C bounds hm
      (b := 1 / 96) (by norm_num) le_rfl
  obtain ⟨s, B, hs, hB, hMarks⟩ :=
    coefficientRgPrescribedReferenceQuarticMarks_le_of_analytic_and_shellControl C bounds hm
  refine ⟨min (r / 12) (s / 4), 4 * B,
    lt_min (div_pos hr (by norm_num)) (div_pos hs (by norm_num)), by positivity, ?_⟩
  intro D e he he₀ hlin hS j v hv k
  have h₁ : 3 * (4 * e) ≤ r := by linarith [he₀.trans (min_le_left _ _)]
  have h₂ : 4 * e ≤ s := by linarith [he₀.trans (min_le_right _ _)]
  obtain ⟨ha, hb⟩ := hAna D (3 * (4 * e)) (by positivity) h₁ hlin hS j
  obtain ⟨hSmark, hBmark⟩ := hMarks D j (4 * e) (by positivity) h₂ hlin
    (fun u hu k _ => hS u hu k) ha hb v (mem_ball_zero_iff.mp hv.1).le
    (mem_ball_zero_iff.mp hv.2).le k
  have hscale : B * (4 * e) = (4 * B) * e := by ring
  simpa only [hscale] using And.intro hSmark hBmark

end TiltedIsing.Impl.RG
