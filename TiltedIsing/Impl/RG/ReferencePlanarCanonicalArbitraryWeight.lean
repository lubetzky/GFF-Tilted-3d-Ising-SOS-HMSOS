-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFixedScaleIdentification
public import TiltedIsing.Impl.RG.ReferencePlanarTheoremOneInterface
import Mathlib.Tactic

/-! # Canonical planar marks with adjustable degree reserve -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The canonical retained marks agree with the endpoint obtained using any
admissible degree reserve. The reserve may therefore be chosen for a fixed
sampling scale before the coupling radius is chosen. -/
theorem referencePlanar_canonicalMarks_of_degreeReserve [JetSamplingKernel]
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ γ : ℝ, ∃ B : ℝ≥0∞, 0 < κ ∧ 0 < γ ∧ B ≠ ⊤ ∧
    ∀ (g : ℂ) (a : ℝ≥0∞), ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
      4 * a * ENNReal.ofReal ε < 1 →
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
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_theoremOne_of_endpoint ε hε hsmall
  refine ⟨κ, γ, B, hκ, hγ, hB, ?_⟩
  intro g a hg ha
  obtain ⟨ν, hν, hs, hOne⟩ := H g a hg ha
  obtain ⟨κ₀, γ₀, B₀, hκ₀, hγ₀, hB₀, hcert⟩ :=
    referencePlanar_canonicalEndpoint_certificate
  let A : ℕ → ℕ → ℝ≥0∞ := fun f r =>
    (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
      (1 - 3 / 4 : ℝ≥0∞)⁻¹
  have ht : (3 / 4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hA : ∀ f r, A f r ≠ ⊤ := by
    intro f r
    have hγ0 : ENNReal.ofReal γ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ)
    have hi : (1 - 3 / 4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [ne_of_gt (tsub_pos_iff_lt.mpr ht)]
    unfold A
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top (by simpa using hγ0)))) hi
  have heq := referencePlanar_fixedScale_coefficients_eq_of_cutoffLimit
    κ₀ γ₀ B₀ hκ₀.le hγ₀ hB₀ referencePlanar_canonicalEndpoint ν hcert
    κ hκ.le A (3/4) hA ht (by
      intro f hf α r N
      have h := hν f hf α r N
      dsimp only at h
      have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
          Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
      rw [hj] at h
      change _ ≤ (_ * _) * _
      rw [mul_right_comm]
      exact h)
  obtain ⟨hc, hm⟩ := referencePlanar_retainedMarks_series_eq_of_witness
    referencePlanar_canonicalEndpoint ν g hs heq
  exact ⟨ν, hs, hc, hm, hOne⟩

end TiltedIsing.Impl.RG
