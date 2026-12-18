-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonMarkAllWeights
public import TiltedIsing.Impl.RG.ReferencePlanarFixedScaleDegreeChoice
import Mathlib.Tactic

/-! # Common planar marks at a fixed initial scale

The reference cutoff is fixed before the norm parameters and coupling. -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The common retained series has a finite linear initial-mark bound at each
fixed admissible scale. Its coefficients do not depend on the coupling. -/
theorem referencePlanar_commonMarks_initialBound_fixedScale [JetSamplingKernel] :
    ∃ γ : ℝ, 0 < γ ∧
    ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∃ κr ρr : ℝ, 0 < κr ∧ 0 < ρr ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients
        (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ V.normAt κr ρr (infraredScale D 0) ≤
        A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  obtain ⟨cS, c, C, c₀, κ, γ, ρ, B, hcS, hc, hC, hc₀, hκ, hγ, hρ, hB, μ, hμ, H⟩ :=
    referencePlanar_commonMarks_initialBound_allWeights
  refine ⟨γ, hγ, μ, ?_⟩
  intro D hD hd
  let s := infraredScale D 0
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  obtain ⟨κ', κr, hκ', hκ'κ, hκc, hκr, hκrc, hκs⟩ :=
    referencePlanar_decay_parameter_choice κ c₀ c s hκ hc₀ hc hs
  let Q : ℝ≥0∞ := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
  obtain ⟨ρr, hρr, ha⟩ := referencePlanar_degree_parameter_choice_reserve
    (Real.sqrt s) ρ Q (Real.sqrt_nonneg _) hρ ENNReal.ofReal_ne_top
  let A := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
    (ENNReal.ofReal (s^(-2 : ℝ)) * ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 4)))
  have hgap : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [ne_of_gt (tsub_pos_iff_lt.mpr hgap)]
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hB,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hB) hi⟩) (by norm_num))))
  refine ⟨κr, ρr, hκr, hρr, A, hA, ?_⟩
  intro g hg
  obtain ⟨ht, Ht⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p ν k V
  have hh := Ht D hD hd κ' hκ'.le hκ'κ hκc κr ρr hκr hκrc hρr.le hκs ha p
  refine ⟨hh.1, ?_⟩
  simpa only [A, mul_assoc] using hh.2

/-- Fixed-scale bound retaining the quantitative cutoff convergence of its coefficients. -/
theorem referencePlanar_commonMarks_initialBound_fixedScale_with_convergence [JetSamplingKernel] :
    ∃ κ γ : ℝ, ∃ B : ℝ≥0∞, 0 < κ ∧ 0 < γ ∧ B ≠ ⊤ ∧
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
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∃ κr ρr : ℝ, 0 < κr ∧ 0 < ρr ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients
        (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ V.normAt κr ρr (infraredScale D 0) ≤
        A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  obtain ⟨cS, c, C, c₀, κ, γ, ρ, B, hcS, hc, hC, hc₀, hκ, hγ, hρ, hB, μ, hμ, H⟩ :=
    referencePlanar_commonMarks_initialBound_allWeights
  refine ⟨κ, γ, B, hκ, hγ, hB, μ, hμ, ?_⟩
  intro D hD hd
  let s := infraredScale D 0
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  obtain ⟨κ', κr, hκ', hκ'κ, hκc, hκr, hκrc, hκs⟩ :=
    referencePlanar_decay_parameter_choice κ c₀ c s hκ hc₀ hc hs
  let Q : ℝ≥0∞ := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
  obtain ⟨ρr, hρr, ha⟩ := referencePlanar_degree_parameter_choice_reserve
    (Real.sqrt s) ρ Q (Real.sqrt_nonneg _) hρ ENNReal.ofReal_ne_top
  let A := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
    (ENNReal.ofReal (s^(-2 : ℝ)) * ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 4)))
  have hgap : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [ne_of_gt (tsub_pos_iff_lt.mpr hgap)]
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hB,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hB) hi⟩) (by norm_num))))
  refine ⟨κr, ρr, hκr, hρr, A, hA, ?_⟩
  intro g hg
  obtain ⟨ht, Ht⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p ν k V
  have hh := Ht D hD hd κ' hκ'.le hκ'κ hκc κr ρr hκr hκrc hρr.le hκs ha p
  refine ⟨hh.1, ?_⟩
  simpa only [A, mul_assoc] using hh.2

/-- The common retained marks obey the same bound after periodization, uniformly
in finite-index lattices and unit twists. -/
theorem referencePlanar_commonMarks_periodized_fixedScale [JetSamplingKernel] :
    ∃ γ : ℝ, 0 < γ ∧
    ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∃ κr ρr : ℝ, ∃ (hκr : 0 < κr) (hρr : 0 < ρr), ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients
        (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ ∃ hV : V.FiniteAt κr ρr (infraredScale D 0),
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1),
        ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κr ρr (infraredScale D 0)
          hκr.le hρr (div_pos D.dStar.property (by positivity)) hV‖ ≤
          A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  obtain ⟨γ, hγ, μ, H⟩ := referencePlanar_commonMarks_initialBound_fixedScale
  refine ⟨γ, hγ, μ, ?_⟩
  intro D hD hd
  obtain ⟨κr, ρr, hκr, hρr, A, hA, H⟩ := H D hD hd
  refine ⟨κr, ρr, hκr, hρr, A, hA, ?_⟩
  intro g hg
  obtain ⟨ht, Ht⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p ν k V
  obtain ⟨hirr, hb⟩ := Ht p
  have htop : A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) ≠ ⊤ := by
    exact ENNReal.mul_ne_top hA (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hγ))))
  have hV : V.FiniteAt κr ρr (infraredScale D 0) := hb.trans_lt (lt_top_iff_ne_top.mpr htop)
  refine ⟨hirr, hV, ?_⟩
  intro Γ _ θ hθ
  exact (referencePlanar_periodize_norm_le V Γ θ hθ κr ρr (infraredScale D 0)
    hκr.le hρr (div_pos D.dStar.property (by positivity)) hV).trans hb

/-- Periodization retains the same cutoff-limit witness and its estimate. -/
theorem referencePlanar_commonMarks_periodized_fixedScale_with_convergence [JetSamplingKernel] :
    ∃ κ γ : ℝ, ∃ B : ℝ≥0∞, 0 < κ ∧ 0 < γ ∧ B ≠ ⊤ ∧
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
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∃ κr ρr : ℝ, ∃ (hκr : 0 < κr) (hρr : 0 < ρr), ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients
        (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ ∃ hV : V.FiniteAt κr ρr (infraredScale D 0),
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1),
        ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κr ρr (infraredScale D 0)
          hκr.le hρr (div_pos D.dStar.property (by positivity)) hV‖ ≤
          A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  obtain ⟨κ, γ, B, hκ, hγ, hB, μ, hμ, H⟩ :=
    referencePlanar_commonMarks_initialBound_fixedScale_with_convergence
  refine ⟨κ, γ, B, hκ, hγ, hB, μ, hμ, ?_⟩
  intro D hD hd
  obtain ⟨κr, ρr, hκr, hρr, A, hA, H⟩ := H D hD hd
  refine ⟨κr, ρr, hκr, hρr, A, hA, ?_⟩
  intro g hg
  obtain ⟨ht, Ht⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p ν k V
  obtain ⟨hirr, hb⟩ := Ht p
  have htop : A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) ≠ ⊤ := by
    exact ENNReal.mul_ne_top hA (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hγ))))
  have hV : V.FiniteAt κr ρr (infraredScale D 0) := hb.trans_lt (lt_top_iff_ne_top.mpr htop)
  refine ⟨hirr, hV, ?_⟩
  intro Γ _ θ hθ
  exact (referencePlanar_periodize_norm_le V Γ θ hθ κr ρr (infraredScale D 0)
    hκr.le hρr (div_pos D.dStar.property (by positivity)) hV).trans hb

end TiltedIsing.Impl.RG
