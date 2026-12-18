-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
import Mathlib.Tactic

/-! # Coupling-independent width-dependent endpoint coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- For a fixed positive width, the cutoff limits can be selected once, before
choosing a coupling. The estimate is orderwise and includes every retained
even degree. -/
theorem referencePlanar_width_commonCoefficients (width ε : ℝ)
    (hwidth : 0 < width) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
        let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
        let U := ((ENNReal.ofReal γ)^(r+1) * (ENNReal.ofReal ρ)^0 *
          (ENNReal.ofReal ε⁻¹)^f)⁻¹
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (μ f α r - referencePlanar_widthCoefficient (r := r+1) width
            (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
          (2 * B * U) * (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_widthEndpointCoefficient_limit width hwidth ε hε hsmall
  let μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ := fun f α r =>
    if hf : 2 ≤ f ∧ Even f then
      Classical.choose (H f 0 hf (r+1) (Fin.elim0 : Fin 0 → Bool) α)
    else 0
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, μ, ?_⟩
  intro f hf α r N
  dsimp only [μ]
  rw [dif_pos hf]
  exact (Classical.choose_spec (H f 0 hf (r+1) (Fin.elim0 : Fin 0 → Bool) α)).2 N

end TiltedIsing.Impl.RG
