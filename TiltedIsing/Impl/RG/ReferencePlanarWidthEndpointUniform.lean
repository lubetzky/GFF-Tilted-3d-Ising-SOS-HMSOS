-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointEvaluation
import Mathlib.Tactic

/-! # Uniform joint bounds at the planar matching-scale endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The joint bounds used in the endpoint construction follow from the planar
uniform comparison, with a strictly positive coupling fugacity. -/
theorem referencePlanar_widthEndpoint_jointBounds (width : ℝ) (hwidth : 0 < width) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      (∀ N : ℕ, referenceUV_uvNormScale 0 *
        referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ 0)
          (referencePlanar_widthSteinerInputMass width 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B) ∧
      (∀ N : ℕ, referencePlanar_widthNormalizedCutoffDifference width 0 (N + 1) N κ ε ρ
        (ENNReal.ofReal γ) ≤ 2 * B * (3 / 4 : ℝ≥0∞) ^ N) := by
  obtain ⟨κ, hκ, ρ, hρ, γ₀, hγ₀, K, hK, d, hd, H⟩ :=
    referencePlanar_widthUniformComparison width hwidth ε hε hsmall
  let γ := γ₀ / 2
  let B := ENNReal.ofReal (K + d)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγle : γ ≤ γ₀ := by dsimp [γ]; linarith
  obtain ⟨habs, hdiff⟩ := H γ hγ.le hγle
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, ENNReal.ofReal_ne_top, ?_, ?_⟩
  · intro N
    exact (habs 0 N le_rfl).2
  · intro N
    refine (hdiff 0 N 1 le_rfl).trans_eq ?_
    dsimp [B]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (K + d)),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow]
    · norm_num [ENNReal.ofReal_div_of_pos]
    · positivity

/-- Uniform endpoint bounds yield cutoff limits for every positive even
fermion degree and every joint coupling and source order. -/
theorem referencePlanar_widthEndpointCoefficient_limit (width : ℝ) (hwidth : 0 < width) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (f q : ℕ) (hf : 2 ≤ f ∧ Even f) (r : ℕ)
        (χ : Fin q → Bool) (α : Fin f → Bool × Bool),
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
      let U := ((ENNReal.ofReal γ)^r * (ENNReal.ofReal ρ)^q *
        (ENNReal.ofReal ε⁻¹)^f)⁻¹
      ∃ μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ,
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation) ≤
          (B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * U ∧
        ∀ N : ℕ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (μ - referencePlanar_widthCoefficient (r := r) width χ α 0 N j).variation) ≤
          (2 * B * U) * (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, hAbs, hΔ⟩ :=
    referencePlanar_widthEndpoint_jointBounds width hwidth ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro f q hf r χ α
  exact referencePlanar_widthEndpointCoefficient_limit_of_jointBounds width hf κ ε ρ hκ.le hε hρ
    (ENNReal.ofReal γ) B (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top
    hB hAbs hΔ r χ α

/-- The source-free coupling series has a finite weighted degree sum on
the coupling disc supplied by the planar uniform comparison. -/
theorem referencePlanar_widthEndpoint_evaluate_sourceFree (width : ℝ) (hwidth : 0 < width) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (g : ℂ) (a : ℝ≥0∞), ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
        4 * a * ENNReal.ofReal ε < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ f α r, ¬ (2 ≤ f ∧ Even f) → μ f α r = 0) ∧
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (μ f α r - referencePlanar_widthCoefficient (r := r + 1) width
              (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
            (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κ x ∂
              (referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)).variation) ≤
          (B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
            (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
            (1 - 4 * a * ENNReal.ofReal ε)⁻¹ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, hAbs, hΔ⟩ :=
    referencePlanar_widthEndpoint_jointBounds width hwidth ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro g a hg ha
  exact referencePlanar_widthEndpoint_evaluate_sourceFree_of_jointBounds width κ ε ρ hκ.le hε hρ
    (ENNReal.ofReal γ) B (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top
    hB hAbs hΔ g a hg ha

end TiltedIsing.Impl.RG
