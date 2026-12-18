-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarDegreeReserveChoice
import Mathlib.Tactic

/-! # Planar endpoint at a prescribed degree weight

The degree weight is fixed before selecting the ultraviolet parameter and the
coupling radius. This is an intermediate estimate for the fixed-scale marks.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Every finite degree weight has a canonical planar endpoint estimate on a
sufficiently small coupling disc. -/
theorem referencePlanar_canonicalMarks_of_prescribedDegree [JetSamplingKernel]
    (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    ∃ ε κ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < ε ∧ 4 * a * ENNReal.ofReal ε < 1 ∧ 0 < κ ∧ 0 < γ ∧ B ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
    ∃ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    ∃ hs : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤,
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients
      referencePlanar_canonicalEndpoint f α r).variation Set.univ) ≠ ⊤,
      referencePlanar_endpointMarks
        (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) •
          referencePlanar_retainedCoefficients referencePlanar_canonicalEndpoint f α r) (ht f α)) =
      referencePlanar_endpointMarks
        (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α)) ∧
      ∀ κ' : ℝ, κ' ≤ κ → ReferencePlanarTheoremOne
        (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α))
        κ' a ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
          (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
          (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
          (1 - 4 * a * ENNReal.ofReal ε)⁻¹) := by
  obtain ⟨ε, hε, hsmall, haε⟩ := referencePlanar_degreeReserve_exists a ha
  obtain ⟨κ, γ, B, hκ, hγ, hB, H⟩ :=
    referencePlanar_canonicalMarks_of_degreeReserve ε hε hsmall
  exact ⟨ε, κ, γ, B, hε, haε, hκ, hγ, hB, fun g hg => H g a hg haε⟩

end TiltedIsing.Impl.RG
