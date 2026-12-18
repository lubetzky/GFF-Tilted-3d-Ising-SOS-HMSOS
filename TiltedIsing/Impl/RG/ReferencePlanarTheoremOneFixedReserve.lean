-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTheoremOneHalfDisc
import Mathlib.Tactic

/-! # A fixed reserve for the planar endpoint

The auxiliary small parameter in the half-disc construction can be fixed once
and for all. This removes its smallness hypotheses from downstream uses.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The planar half-disc estimate with a fixed numerical auxiliary reserve.
The cutoff convergence clause continues to identify the endpoint measures. -/
theorem referencePlanar_theoremOne_fixedReserve :
    ∃ κ γ ρ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < γ ∧ 0 < ρ ∧ B ≠ ⊤ ∧
      ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (μ f α r - referencePlanar_coefficient (r := r + 1)
              (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
            (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
              ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
        ReferencePlanarTheoremOne
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          κ (ENNReal.ofReal (2 * ρ))
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))) := by
  have hsqrt : Real.sqrt 1000 ≤ 32 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  apply referencePlanar_theoremOne_halfDisc (1 / 4096) (by norm_num)
  nlinarith

end TiltedIsing.Impl.RG
