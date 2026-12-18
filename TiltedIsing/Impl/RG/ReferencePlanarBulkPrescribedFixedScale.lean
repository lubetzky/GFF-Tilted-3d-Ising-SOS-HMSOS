-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPrescribedFixedScale
import Mathlib.Tactic

/-! # Bulk initial marks at a prescribed degree weight -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The fixed-scale bulk initial mark has a finite linear coupling bound,
for any prescribed positive degree weight. -/
theorem referencePlanar_canonicalMarks_bulk_prescribedWeight [JetSamplingKernel] :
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
    V.IsIrrelevant ∧ V.normAt κr ρr (infraredScale D 0) ≤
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
  refine ⟨hi, ?_⟩
  calc
    V.normAt κr ρr s ≤ _ := hv
    _ ≤ A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
      have ht := referencePlanar_coupling_factor_le (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) hg
      have hh := mul_le_mul' (le_refl (B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹)) ht
      have hh := mul_le_mul' hh (le_refl ((1 - b)⁻¹))
      have hh := mul_le_mul' (le_refl (ENNReal.ofReal (s^(-2 : ℝ)))) hh
      have hh := mul_le_mul' (le_refl (ENNReal.ofReal (2+48/κr^4))) hh
      have hh := mul_le_mul' (le_refl (ENNReal.ofReal (3*cS))) hh
      simpa only [A, b, mul_assoc, mul_left_comm, mul_comm] using hh

end TiltedIsing.Impl.RG
