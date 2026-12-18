-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyParameters
import Mathlib.Tactic

/-! # Common numerical margins for moving first-step classes -/

public section

namespace TiltedIsing.Impl.RG

/-- Numerical inputs for one choice of the white Gram scale and of the
exceptional-form and coefficient-error tolerances. The cutoff scale is
fixed, and the ordinary Gram mass and exterior cost have common bounds
(Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
structure CoefficientRgFirstNodeUniformInputs {ι : Type*}
    (C : ι → FirstStepFamilyConstants) (P : ι → ℝ) (c P₀ d G E : ℝ) : Prop where
  degree_nonneg : 0 ≤ c
  pressure_pos : 0 < P₀
  scale_pos : 0 < d
  margin : E * Real.sqrt d ≤ P₀ / 32
  pressure : ∀ i, P₀ ≤ P i
  scale : ∀ i, (C i).scale = d
  gram : ∀ i, (C i).ordinaryMass ≤ G
  external_cost : ∀ i, firstStepFamilyExternalCostConstant (C i) c ≤ E

/-- A common lower pressure and common upper costs give the same negative
fat-node exponent as the fixed-class calculation. The Gram scale and both
tolerances are chosen before the class index. -/
theorem coefficientRgFirstNode_uniformParameters_of_inputs {ι : Type*}
    {C : ι → FirstStepFamilyConstants} {P : ι → ℝ} {c P₀ d G E : ℝ}
    (h : CoefficientRgFirstNodeUniformInputs C P c P₀ d G E) :
    ∃ u η₀ ε₀ : ℝ, 0 < u ∧ 0 < η₀ ∧ 0 < ε₀ ∧
      ∀ i η ε, 0 ≤ η → η ≤ η₀ → ε ≤ ε₀ →
        firstNodeExponent (P i) η ε u (firstStepFamilyExternalCostConstant (C i) c)
          (C i).scale (1 + (3 * (C i).ordinaryMass) / u +
            firstStepFamilyExternalCostConstant (C i) c / Real.sqrt (C i).scale) ≤ -P i / 4 := by
  let u := Real.sqrt (P₀ / 16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity [h.pressure_pos])
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr h.scale_pos
  let A := 1 + (3 * G) / u + E / Real.sqrt d
  let B := 1 + |Real.log A|
  have hB : 0 < B := by dsimp [B]; positivity
  let η₀ := P₀ / (16 * B)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity [h.pressure_pos]
  refine ⟨u, η₀, P₀ / 16, hu, hη₀, by positivity [h.pressure_pos], ?_⟩
  intro i η ε hη hη₁ hε
  let Eᵢ := firstStepFamilyExternalCostConstant (C i) c
  let Aᵢ := 1 + (3 * (C i).ordinaryMass) / u + Eᵢ / Real.sqrt d
  have hAᵢ : 0 < Aᵢ := by
    have he : 0 ≤ Eᵢ := by
      dsimp only [Eᵢ, firstStepFamilyExternalCostConstant]
      positivity [h.degree_nonneg, (C i).externalMass_pos]
    dsimp only [Aᵢ]
    positivity [(C i).ordinaryMass_pos]
  have hAA : Aᵢ ≤ A := by
    dsimp only [Aᵢ, A]
    exact add_le_add
      (add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.gram i) (show (0 : ℝ) ≤ 3 by norm_num)) hu.le) 1)
      (div_le_div_of_nonneg_right (h.external_cost i) hs.le)
  have hlog : 1 / 2 + Real.log Aᵢ ≤ B := by
    have hl := Real.log_le_log hAᵢ hAA
    dsimp only [B]
    linarith [le_abs_self (Real.log A)]
  have hηB : η * (1 / 2 + Real.log Aᵢ) ≤ P₀ / 16 := by
    calc
      _ ≤ η * B := mul_le_mul_of_nonneg_left hlog hη
      _ ≤ η₀ * B := mul_le_mul_of_nonneg_right hη₁ hB.le
      _ = P₀ / 16 := by dsimp only [η₀]; field_simp
  have hu₂ : u ^ 2 = P₀ / 16 := Real.sq_sqrt (by positivity [h.pressure_pos])
  have he := (mul_le_mul_of_nonneg_right (h.external_cost i) hs.le).trans h.margin
  rw [h.scale i]
  change -(P i - η) / 2 + ε + (u ^ 2 / 2 + Eᵢ * Real.sqrt d) +
    η * Real.log Aᵢ ≤ -P i / 4
  nlinarith [h.pressure i]

end TiltedIsing.Impl.RG
