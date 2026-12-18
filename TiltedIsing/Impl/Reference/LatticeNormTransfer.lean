-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic.Ring

/-! # Legwise sampling costs in the derivative-labelled norm -/

public section

open MeasureTheory TiltedIsing.Impl.RG
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The spatial reconstruction bound of the proof of Lemma 5.49 [`lem:gaussian-uv-input`] costs a factor
`B` per occurrence. At the same chart period and scales, a bound of this
form on each signed coefficient is paid in the labelled mass by using
degree weight `B * ρ` on the incoming measure and a factor `B ^ m` for the
source slots. The derivative labels and engineering scales are shared. -/
theorem nativeJetFamilyMass_le_of_legwiseReconstruction {I : Type*} {m : ℕ}
    (f : I → ℕ) (T κ ρ s r : ℝ) [Fact (0 < r*T)]
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (B : ℝ≥0)
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hrow : ∀ l,
      (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂(V l).variation) ≤
        (B : ℝ≥0∞) ^ (f l + m) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂(U l).variation) :
    nativeJetFamilyMass f T κ ρ s r dirs V ≤
      (B : ℝ≥0∞) ^ m * nativeJetFamilyMass f T κ ((B : ℝ) * ρ) s r dirs U := by
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  unfold nativeJetMass
  refine (mul_le_mul' le_rfl (hrow l)).trans_eq ?_
  have hfactor : ENNReal.ofReal (((B : ℝ) * ρ)^f l * (Real.sqrt s)^f l *
        s^(ordinaryJetOrder (dirs l) + m) / s^2) =
      (B : ℝ≥0∞)^f l *
        ENNReal.ofReal (ρ^f l * (Real.sqrt s)^f l * s^(ordinaryJetOrder (dirs l) + m) / s^2) := by
    rw [show ((B : ℝ) * ρ)^f l * (Real.sqrt s)^f l *
        s^(ordinaryJetOrder (dirs l) + m) / s^2 =
        (B : ℝ)^f l * (ρ^f l * (Real.sqrt s)^f l *
          s^(ordinaryJetOrder (dirs l) + m) / s^2) by rw [mul_pow]; ring]
    rw [ENNReal.ofReal_mul (pow_nonneg B.coe_nonneg _), ENNReal.ofReal_pow B.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  rw [hfactor, pow_add (B : ℝ≥0∞) (f l) m]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
