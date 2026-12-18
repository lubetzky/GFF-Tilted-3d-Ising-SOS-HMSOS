-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointPeriodizedLinear
public import TiltedIsing.Impl.RG.ReferencePlanarTheoremOneFixedReserve
import Mathlib.Tactic

/-! # Fixed-reserve periodized planar endpoint

The numerical reserve is chosen before the shell datum and coupling. This is
an intermediate bound toward; the remaining constants depend on the shell
datum.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A planar variation bound remains valid at any smaller degree weight. -/
theorem referencePlanar_theoremOne_mono_degree
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ : ℝ) (a b M : ℝ≥0∞) (hab : a ≤ b)
    (h : ReferencePlanarTheoremOne ν κ b M) :
    ReferencePlanarTheoremOne ν κ a M := by
  refine ⟨h.1, ?_⟩
  apply le_trans _ h.2
  apply ENNReal.tsum_le_tsum
  intro f
  exact mul_le_mul' (pow_le_pow_left₀ (by positivity) hab f) le_rfl

/-- The periodized endpoint bound with the auxiliary smallness parameter fixed. -/
theorem referencePlanar_periodized_endpoint_fixedReserve :
    ∃ cS cT C c₀ : ℝ, 1 ≤ cS ∧ 0 < cT ∧ 0 < C ∧ 0 < c₀ ∧
    ∃ γ κ : ℝ, ∃ Bt : ℝ≥0∞, 0 < γ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∃ κr ρr : ℝ, ∃ (hκr : 0 < κr) (hρr : 0 < ρr),
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r + 1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
        (2 * Bt * ((ENNReal.ofReal (1 / 4096 : ℝ))^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
          (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
    ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ V.FiniteAt κr ρr (infraredScale D 0) ∧
      let s := infraredScale D 0
    let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
    let A := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
      (ENNReal.ofReal (s^(-2 : ℝ)) *
        ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 4)))
    A ≠ ⊤ ∧ ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
        (hV : V.FiniteAt κr ρr (infraredScale D 0)),
        ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κr ρr (infraredScale D 0)
          (le_of_lt hκr) hρr (div_pos D.dStar.property (by positivity)) hV‖ ≤ A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  have hsqrt : Real.sqrt 1000 ≤ 32 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  obtain ⟨cS, cT, C, c₀, hcS, hcT, hC, hc₀, H⟩ :=
    referencePlanar_periodized_endpoint_linear
  refine ⟨cS, cT, C, c₀, hcS, hcT, hC, hc₀, ?_⟩
  apply H (1 / 4096) (by norm_num)
  nlinarith

end TiltedIsing.Impl.RG
