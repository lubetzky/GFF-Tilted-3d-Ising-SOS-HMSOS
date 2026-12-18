-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonMarks
import Mathlib.Tactic

/-! # Summability of common retained endpoint coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Extend retained coefficients by zero in the unused sectors. -/
@[expose] noncomputable def referencePlanar_retainedCoefficients
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  fun f α r => if 2 ≤ f ∧ Even f then μ f α r else 0

/-- A summable witness agreeing in retained degrees supplies summability for
one common coefficient family, with unused sectors set to zero. -/
theorem referencePlanar_retainedCoefficients_summable_of_witness
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (g : ℂ)
    (hν : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤)
    (h : ∀ f, 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r) :
    ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤ := by
  classical
  intro f α
  by_cases hf : 2 ≤ f ∧ Even f
  · have heq : (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) =
        (fun r => g^(r+1) • ν f α r) := by
      funext r
      simp [referencePlanar_retainedCoefficients, hf, h f hf.1 hf.2 α r]
    have ht : (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) =
        ∑' r, (g^(r+1) • ν f α r).variation Set.univ := by
      apply tsum_congr
      intro r
      rw [congrFun heq r]
    rw [ht]
    exact hν f α
  · simp [referencePlanar_retainedCoefficients, hf]

/-- The common retained series exists and gives exactly the same marks as
any summable witness with the same retained coefficients. -/
theorem referencePlanar_retainedMarks_series_eq_of_witness
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (g : ℂ)
    (hν : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤)
    (h : ∀ f, 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r) :
    ∃ hμ : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
      referencePlanar_endpointMarks
        (fun f α => referenceUV_sumCoefficients
          (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (hμ f α)) =
      referencePlanar_endpointMarks
        (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hν f α)) := by
  classical
  let hμ := referencePlanar_retainedCoefficients_summable_of_witness μ ν g hν h
  refine ⟨hμ, referencePlanar_endpointMarks_series_eq_of_retained _ ν g hμ hν ?_⟩
  intro f hf he α r
  simp [referencePlanar_retainedCoefficients, hf, he, h f hf he α r]

/-- One coupling-independent family has summable retained series on the
fixed half-disc, and its marks agree with a planar weighted-bound witness. -/
theorem referencePlanar_fixedReserve_commonMarks :
    ∃ κ γ ρ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < γ ∧ 0 < ρ ∧ B ≠ ⊤ ∧
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
      ∃ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∃ hs : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤,
      ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
        referencePlanar_endpointMarks
          (fun f α => referenceUV_sumCoefficients
            (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)) =
        referencePlanar_endpointMarks
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α)) ∧
        ReferencePlanarTheoremOne
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α))
          κ (ENNReal.ofReal (2 * ρ))
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))) := by
  obtain ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, μ, H⟩ :=
    referencePlanar_fixedReserve_commonCoefficients
  refine ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, μ, ?_⟩
  intro g hg
  obtain ⟨ν, heq, hs, hOne⟩ := H g hg
  obtain ⟨ht, hmarks⟩ := referencePlanar_retainedMarks_series_eq_of_witness μ ν g hs heq
  exact ⟨ν, hs, ht, hmarks, hOne⟩

end TiltedIsing.Impl.RG
