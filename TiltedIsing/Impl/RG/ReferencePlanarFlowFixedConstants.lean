-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
public import TiltedIsing.Impl.RG.ReferencePlanarBulkPrescribedFixedScale
import Mathlib.Tactic

/-! # Fixed flow constants for the planar initial marks -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The flow constants are fixed before the initial norm tolerance is chosen.
The scale and reference data are fixed throughout. -/
theorem referencePlanar_canonicalMarks_flow_fixedConstants [JetSamplingKernel]
    (D : InfraredShellData) (hD : JetSamplingKernel.Valid D 0)
    (hd : 2 * infraredScale D 0 ≤ 1)
    (cS cR c₁ cΓ CL r : ℝ) (hS : 0 < cS) (hR : 0 < cR)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCL : 0 < CL) (hr : 0 < r) :
    ∃ (C : JetFlowConstants) (γ : ℝ), 0 < γ ∧ C.cS = cS ∧ C.cR = cR ∧
      C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ C.CL = CL ∧ C.ε₀ ≤ r ∧
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ≥0∞, 0 < η ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ η →
    ∃ ht : ∀ f α, (∑' n, (g^(n+1) • referencePlanar_retainedCoefficients
      referencePlanar_canonicalEndpoint f α n).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
    let ν := fun f α => referenceUV_sumCoefficients (fun n => g^(n+1) •
      referencePlanar_retainedCoefficients referencePlanar_canonicalEndpoint f α n) (ht f α)
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
    let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
    V.IsIrrelevant ∧ V.normAt C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal δ := by
  obtain ⟨ρ, hρ, hgram, hself⟩ := jetFlow_choose_degree cR cΓ
  have hρ' : 0 < ρ := by linarith
  obtain ⟨γ, κ, hκ, hγ, A, hA, H⟩ :=
    referencePlanar_canonicalMarks_bulk_prescribedWeight D hD hd ρ hρ'
  obtain ⟨C, hCκ, hCS, hCR, hC₁, hCΓ, hCρ, hCCL, hCr⟩ :=
    jetFlow_choose_constants κ cS cR c₁ cΓ ρ CL r hκ hS hR h₁ hΓ hρ hCL hr hgram hself
  refine ⟨C, γ, hγ, hCS, hCR, hC₁, hCΓ, hCCL, hCr, ?_⟩
  intro δ hδ
  let η := min (1 / 2 : ℝ≥0∞) (ENNReal.ofReal δ / (A + 1))
  have hη : 0 < η := by
    apply lt_min (by norm_num)
    exact ENNReal.div_pos_iff.mpr ⟨ne_of_gt (ENNReal.ofReal_pos.mpr hδ),
      ENNReal.add_ne_top.mpr ⟨hA, by norm_num⟩⟩
  refine ⟨η, hη, ?_⟩
  intro g hg
  obtain ⟨ht, H⟩ := H g (hg.trans (min_le_left _ _))
  refine ⟨ht, ?_⟩
  intro p ν k V
  obtain ⟨hi, hb⟩ := H p
  refine ⟨hi, ?_⟩
  rw [hCκ, hCρ]
  calc
    V.normAt κ ρ (infraredScale D 0) ≤ A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := hb
    _ ≤ (A + 1) * (ENNReal.ofReal δ / (A + 1)) :=
      mul_le_mul' (le_add_right le_rfl) (hg.trans (min_le_right _ _))
    _ ≤ ENNReal.ofReal δ := by
      calc
        (A + 1) * (ENNReal.ofReal δ / (A + 1)) =
            ENNReal.ofReal δ * ((A + 1) * (A + 1)⁻¹) := by
          simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ ENNReal.ofReal δ := by
          rw [ENNReal.mul_inv_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hA, by norm_num⟩), mul_one]

end TiltedIsing.Impl.RG
