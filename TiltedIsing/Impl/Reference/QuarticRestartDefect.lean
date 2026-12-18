-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRestartCausalMemory
import Mathlib.Tactic

/-! # Causal feedback on a guarded C.3 quartic prefix -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A three-quarter-rate endpoint bound on the guarded native prefix
gives a half-rate defect after recomputation of the reference ratios.
The memory coefficient and the endpoint constant are independent of the
coupling and the length of the prefix. -/
theorem packet7C3Restart_halfRate_of_threeQuarterForcing
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (J : ℕ) (g : ℂ)
    {F E : ℝ} (hF : 0 ≤ F) (hE : 0 ≤ E) :
    let σ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    let τ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    E * (1 - σ / τ)⁻¹ ≤ τ / 2 →
    ‖z 0‖ ≤ F * ‖g‖ →
    (∀ j ≤ J,
      ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => l k, fun k => z k)‖ ≤
        F * ‖g‖ * σ^j ∧
      ‖(l (j+1) - l j) - coefficientRgPrescribedReferencePrefixBeta D j
        (fun k => l k, fun k => z k)‖ ≤ F * ‖g‖ * σ^j) →
    (∀ j ≤ J,
      let u : Fin (j+1) → ℂ := fun k => z k
      let v : Fin (j+1) → ℂ := fun k => criticalComplexScalarHistory D l k
      let X := E * ∑ k : Fin (j+1), σ^(j-k.val) * ‖u k - v k‖
      ‖criticalComplexPrefixScalar D j (fun k => l k, u) -
        criticalComplexPrefixScalar D j (fun k => l k, v)‖ ≤ X ∧
      ‖coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, u) -
        coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, v)‖ ≤ X) →
    ‖(l (J+1) - l J) - coefficientRgComplexReferencePrefixBeta D J (fun k => l k.val)‖ ≤
      (F * (1 + τ/σ)) * ‖g‖ * τ^J := by
  intro σ τ hSmall hZero hSeed hVariation
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by norm_num) _
  have hστ : σ < τ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hσ₁ : σ ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have h := packet7C3Restart_causalDefect_le_of_seedForcing_and_ratioVariation D l z
    (fun j => l (j+1) - l j) J hσ hσ₁ hστ (mul_nonneg hF (norm_nonneg g)) hE
    hSmall hZero hSeed hVariation J le_rfl
  refine h.2.trans_eq ?_
  ring

end TiltedIsing.Impl.Reference
