-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFlowFixedConstants
import Mathlib.Tactic

/-! # Fixed flow constants for singleton planar marks -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The flow record is fixed before the singleton initial tolerance is chosen. -/
theorem referencePlanar_canonicalMarks_singleton_fixedConstants [JetSamplingKernel]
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
    (∀ _ : Unit, V.IsIrrelevant) ∧
      (∑' _ : Unit, V.normAt C.κ C.ρ (infraredScale D 0)) ≤
        ENNReal.ofReal (3 * C.cS * δ) := by
  obtain ⟨C, γ, hγ, hCS, hCR, hC₁, hCΓ, hCCL, hCr, H⟩ :=
    referencePlanar_canonicalMarks_flow_fixedConstants D hD hd cS cR c₁ cΓ CL r
      hS hR h₁ hΓ hCL hr
  refine ⟨C, γ, hγ, hCS, hCR, hC₁, hCΓ, hCCL, hCr, ?_⟩
  intro δ hδ
  obtain ⟨η, hη, H⟩ := H (3 * cS * δ) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro g hg
  obtain ⟨ht, H⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p ν k V
  obtain ⟨hi, hb⟩ := H p
  refine ⟨fun _ => hi, ?_⟩
  simpa [hCS] using hb

end TiltedIsing.Impl.RG
