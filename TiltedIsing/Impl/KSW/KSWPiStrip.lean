-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiCts
public import TiltedIsing.Impl.KSW.KSWLocalizeDefs

/-! # KSW Lemmas 6.4–6.5: strip lemmas

The column integral over the half-open period `[−1/2, 1/2]` (Eq. (66)):
`∫_{−1/2}^{1/2} log|P̃(e^{2πir}, e^{2πis})| ds = intprect(r)`, valid whenever `β(e^{2πir}) ≠ 0`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory
open scoped Classical Matrix

noncomputable section

theorem ksw_prect_periodic (A : Hessian) (r : ℝ) : Function.Periodic (kswPrect A r) 1 := by
  intro s
  unfold kswPrect
  have : kswCirc (2 * Real.pi * (s + 1)) = kswCirc (2 * Real.pi * s) := by
    unfold kswCirc
    rw [show ((2 * Real.pi * (s + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [this]

/-- Eq. (66) on the half-open period: `∫_{−1/2}^{1/2} log|P̃(e^{2πir}, e^{2πis})| ds = intprect (r)`. -/
theorem ksw_strip_int {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {r : ℝ}
    (hβ : kswBeta A (kswCirc (2 * Real.pi * r)) ≠ 0) :
    ∫ s in (-(1 / 2) : ℝ)..(1 / 2), kswPrect A r s = kswIntPrect A r := by
  obtain ⟨hs, hdet, hg⟩ := ksw_column_hyps hc hA (2 * Real.pi * r)
  have h1 := (ksw_prect_periodic A r).intervalIntegral_add_eq (-(1 / 2)) 0
  have h2 := ksw_column_66_interval hs hdet hg hβ
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
  rw [h1]
  exact h2

end

end TiltedIsing.KSWDraft

