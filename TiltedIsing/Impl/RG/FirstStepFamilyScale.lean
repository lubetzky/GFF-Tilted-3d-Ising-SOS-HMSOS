-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyParameters
import Mathlib.Tactic

/-! # Explicit small scale for the negative fat margin

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. This is a numerical choice before the family members,
not an additional source-node hypothesis.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- A positive explicit scale which controls any exterior constant at most `A`. -/
noncomputable def firstStepFamilyMarginScale (P A : ℝ) : ℝ :=
  min (1/2) ((P/(32*(|A|+1)))^2)

/-- The numerical scale is positive whenever the bare pressure is positive. -/
theorem firstStepFamilyMarginScale_pos {P A : ℝ} (hP : 0 < P) :
    0 < firstStepFamilyMarginScale P A := by
  unfold firstStepFamilyMarginScale
  apply lt_min (by norm_num)
  positivity

/-- This discharges the precise square-root inequality used by the fat-node
argument, uniformly over every exterior cost bounded by `A`. -/
theorem firstStepFamilyMarginScale_spec {P A s E : ℝ} (hP : 0 < P)
    (hs : 0 ≤ s) (hscale : s ≤ firstStepFamilyMarginScale P A) (hE : E ≤ A) :
    s ≤ 1/2 ∧ E * Real.sqrt s ≤ P/32 := by
  have hden : 0 < |A|+1 := by positivity
  have hq : 0 ≤ P/(32*(|A|+1)) := by positivity
  have hsq : s ≤ (P/(32*(|A|+1)))^2 :=
    hscale.trans (min_le_right _ _)
  have hsqrt : Real.sqrt s ≤ P/(32*(|A|+1)) :=
    (Real.sqrt_le_iff).2 ⟨hq, hsq⟩
  refine ⟨hscale.trans (min_le_left _ _), ?_⟩
  calc
    E * Real.sqrt s ≤ (|A|+1)*Real.sqrt s :=
      mul_le_mul_of_nonneg_right (hE.trans ((le_abs_self A).trans (by linarith)))
        (Real.sqrt_nonneg s)
    _ ≤ (|A|+1)*(P/(32*(|A|+1))) := mul_le_mul_of_nonneg_left hsqrt hden.le
    _ = P/32 := by field_simp

/-- An upper bound on the exterior mass and exponent gives a scale-independent
upper bound on the actual class cost. -/
theorem firstStepFamilyExternalCostConstant_le (C : FirstStepFamilyConstants)
    {c b M : ℝ} (hc : 0 ≤ c) (hb : C.externalExponent ≤ b)
    (hM : C.externalMass ≤ M) :
    firstStepFamilyExternalCostConstant C c ≤ c*(3*Real.exp b*M) := by
  unfold firstStepFamilyExternalCostConstant
  apply mul_le_mul_of_nonneg_left _ hc
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by norm_num))
    hM C.externalMass_pos.le (by positivity)

/-- The negative-margin parameter choice now follows from an explicit scale,
with the exterior numerical bounds separated from the family itself. -/
theorem firstStepFamily_parameters_at_marginScale (C : FirstStepFamilyConstants)
    (P c b M : ℝ) (hP : 0 < P) (hc : 0 ≤ c)
    (hb : C.externalExponent ≤ b) (hM : C.externalMass ≤ M)
    (hs : C.scale ≤ firstStepFamilyMarginScale P (c*(3*Real.exp b*M))) :
    ∃ u η₀ ε₀ : ℝ, 0 < u ∧ 0 < η₀ ∧ 0 < ε₀ ∧
      ∀ η ε : ℝ, 0 ≤ η → η ≤ η₀ → ε ≤ ε₀ →
        firstNodeExponent P η ε u (firstStepFamilyExternalCostConstant C c) C.scale
          (1+(3*C.ordinaryMass)/u+
            firstStepFamilyExternalCostConstant C c/Real.sqrt C.scale) ≤ -P/4 := by
  apply firstStepFamily_parameters_of_smallScale C P c hP
  exact (firstStepFamilyMarginScale_spec hP C.scale_pos.le hs
    (firstStepFamilyExternalCostConstant_le C hc hb hM)).2

end TiltedIsing.Impl.RG
