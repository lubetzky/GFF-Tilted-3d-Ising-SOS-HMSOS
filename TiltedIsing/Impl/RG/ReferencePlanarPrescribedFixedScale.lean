-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPrescribedMark
public import TiltedIsing.Impl.RG.ReferencePlanarParameterChoice
import Mathlib.Tactic

/-! # Prescribed degree weight at a fixed initial scale -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Once the initial shell and degree weight are fixed, the sampling reserve
is finite and can be selected before the coupling radius. -/
theorem referencePlanar_canonicalMarks_fixedScale_prescribedWeight [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∀ ρr : ℝ, 0 < ρr →
    ∃ ε κ γ κr : ℝ, ∃ B a : ℝ≥0∞,
      0 < ε ∧ 4 * a * ENNReal.ofReal ε < 1 ∧ 0 < κ ∧ 0 < γ ∧
      0 < κr ∧ B ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients
      referencePlanar_canonicalEndpoint f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
    let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) •
      referencePlanar_retainedCoefficients referencePlanar_canonicalEndpoint f α r) (ht f α)
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
    let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
    V.IsIrrelevant ∧ V.normAt κr ρr (infraredScale D 0) ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
        (ENNReal.ofReal ((infraredScale D 0)^(-2 : ℝ)) *
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
            (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
            (1 - 4 * a * ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_canonicalMarks_initialBound_of_prescribedDegree
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd ρr hρr
  let s := infraredScale D 0
  let a := ENNReal.ofReal (2 * ρr * Real.sqrt s) *
    ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
  have ha : a ≠ ⊤ := by dsimp [a]; finiteness
  obtain ⟨ε, κ, γ, B, hε, haε, hκ, hγ, hB, H⟩ := H a ha
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  obtain ⟨κ', κr, hκ', hκ'κ, hκ'c, hκr, hκrc, hκs⟩ :=
    referencePlanar_decay_parameter_choice κ c₀ c s hκ hc₀ hc hs
  refine ⟨ε, κ, γ, κr, B, a, hε, haε, hκ, hγ, hκr, hB, ?_⟩
  intro g hg
  obtain ⟨ht, H⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p
  exact H D hD hd κ' hκ'.le hκ'κ hκ'c κr ρr hκr hκrc hρr.le hκs le_rfl p

/-- The prescribed-weight estimate also controls every unit-twist periodization. -/
theorem referencePlanar_canonicalMarks_periodized_prescribedWeight [JetSamplingKernel] :
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∀ (ρr : ℝ) (hρr : 0 < ρr),
    ∃ γ κr : ℝ, ∃ (hκr : 0 < κr), 0 < γ ∧
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients
      referencePlanar_canonicalEndpoint f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
    let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) •
      referencePlanar_retainedCoefficients referencePlanar_canonicalEndpoint f α r) (ht f α)
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
    let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
    V.IsIrrelevant ∧ ∃ hV : V.FiniteAt κr ρr (infraredScale D 0),
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1),
      ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κr ρr (infraredScale D 0)
        hκr.le hρr (div_pos D.dStar.property (by positivity)) hV‖ ≤
        A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  intro D hD hd ρr hρr
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_canonicalMarks_fixedScale_prescribedWeight
  obtain ⟨ε, κ, γ, κr, B, a, hε, ha, hκ, hγ, hκr, hB, H⟩ := H D hD hd ρr hρr
  let s := infraredScale D 0
  let b := 4 * a * ENNReal.ofReal ε
  let A := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
    (ENNReal.ofReal (s^(-2 : ℝ)) *
      ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 2 * (1 - b)⁻¹)))
  have hA : A ≠ ⊤ := by
    have hgap : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hi : (1 - (3/4 : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      simp [ne_of_gt (tsub_pos_iff_lt.mpr hgap)]
    have hb : (1 - b)⁻¹ ≠ ⊤ := by
      apply ENNReal.inv_ne_top.mpr
      exact ne_of_gt (tsub_pos_iff_lt.mpr ha)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (by norm_num) hB) hi⟩) (by norm_num)) hb)))
  refine ⟨γ, κr, hκr, hγ, A, hA, ?_⟩
  intro g hg
  have hg' : ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 := lt_of_le_of_lt hg (by norm_num)
  obtain ⟨ht, H⟩ := H g hg'
  refine ⟨ht, ?_⟩
  intro p ν k V
  obtain ⟨hi, hv⟩ := H p
  have hf := referencePlanar_endpoint_majorant_ne_top cS κr s B ‖g‖ₑ
    (ENNReal.ofReal γ) b hB hg' ha
  have hV : V.FiniteAt κr ρr s := hv.trans_lt (lt_top_iff_ne_top.mpr hf)
  refine ⟨hi, hV, ?_⟩
  intro Γ _ θ hθ
  calc
    _ ≤ V.normAt κr ρr s := referencePlanar_periodize_norm_le V Γ θ hθ κr ρr s hκr.le hρr (div_pos D.dStar.property (by positivity)) hV
    _ ≤ _ := hv
    _ ≤ A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
      have ht := referencePlanar_coupling_factor_le (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) hg
      have hh := mul_le_mul' (le_refl (B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹)) ht
      have hh := mul_le_mul' hh (le_refl ((1 - b)⁻¹))
      have hh := mul_le_mul' (le_refl (ENNReal.ofReal (s^(-2 : ℝ)))) hh
      have hh := mul_le_mul' (le_refl (ENNReal.ofReal (2+48/κr^4))) hh
      have hh := mul_le_mul' (le_refl (ENNReal.ofReal (3*cS))) hh
      simpa only [A, b, mul_assoc, mul_left_comm, mul_comm] using hh

end TiltedIsing.Impl.RG
