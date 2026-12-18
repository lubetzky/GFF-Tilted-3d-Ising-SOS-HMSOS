-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFlowFixedSingleton
public import TiltedIsing.Impl.RG.JetKernelTreeInitialMarks
import Mathlib.Tactic

/-! # Canonical planar marks in the marked-tree estimate -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Canonical initial mark at a fixed coupling and summability certificate. -/
@[expose] noncomputable def referencePlanar_flowMark [JetSamplingKernel]
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (g : ℂ)
    (ht : ∀ f α, (∑' n, (g^(n+1) • referencePlanar_retainedCoefficients
      referencePlanar_canonicalEndpoint f α n).variation Set.univ) ≠ ⊤) : JetKernel p :=
  referencePlanar_initialMark D p
    (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0))
    (referencePlanar_endpointMarks (fun f α => referenceUV_sumCoefficients (fun n => g^(n+1) •
      referencePlanar_retainedCoefficients referencePlanar_canonicalEndpoint f α n) (ht f α)))

/-- The fixed flow record supplies a small canonical singleton mark with the
summability certificate incorporated in the mark's definition. -/
theorem referencePlanar_flowMark_singleton [JetSamplingKernel]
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
      (∀ _ : Unit, (referencePlanar_flowMark D p g ht).IsIrrelevant) ∧
      (∑' _ : Unit, (referencePlanar_flowMark D p g ht).normAt C.κ C.ρ
        (infraredScale D 0)) ≤ ENNReal.ofReal (3 * C.cS * δ) := by
  exact referencePlanar_canonicalMarks_singleton_fixedConstants D hD hd cS cR c₁ cΓ CL r
    hS hR h₁ hΓ hCL hr

/-- Remaining hypotheses for applying the marked-tree estimate to a history. -/
structure ReferencePlanarMarkedTreeFlow {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε δ : ℝ) : Prop where
  δε : δ ≤ ε
  εbound : ε ≤ C.ε₀
  step : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
    jetKernelOneStepSelfConstant ε (H.normalization h)
  norm : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε
  reserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
    4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1
  trim : ∀ h ≤ j, ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h)
  localBound : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε
  small : ∀ h ≤ j, (C.c₁ / C.cΓ) *
    (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1

/-- For canonical marks, the singleton estimate discharges the initial inputs
of the marked-tree bound. -/
theorem referencePlanar_flowMark_markedTrees_of_flow [JetSamplingKernel]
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
    ∀ (p : Fin 2 → ℝ × ℝ) (G : JetKernelIntegration p)
      (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ),
    ReferencePlanarMarkedTreeFlow C G D H j ε δ → ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreeInitialMarkedFamily G D H
        (fun _ : Unit => referencePlanar_flowMark D p g ht) h t).normAt
        C.κ C.ρ (infraredScale D h)) ≤ ENNReal.ofReal
          (jetKernelTreeInitialTangent
            (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
              (Real.sqrt C.cΓ / C.ρ) ^ 2)
            (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h *
              (3 * C.cS * δ)) := by
  obtain ⟨C, γ, hγ, hCS, hCR, hC₁, hCΓ, hCCL, hCr, H⟩ :=
    referencePlanar_flowMark_singleton D hD hd cS cR c₁ cΓ CL r hS hR h₁ hΓ hCL hr
  refine ⟨C, γ, hγ, hCS, hCR, hC₁, hCΓ, hCCL, hCr, ?_⟩
  intro δ hδ
  obtain ⟨η, hη, H⟩ := H δ hδ
  refine ⟨η, hη, ?_⟩
  intro g hg
  obtain ⟨ht, H⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro p G H' j ε hf
  obtain ⟨hi, hb⟩ := H p
  exact jetKernelTreeInitialMarkedFamily_sum_normAt_le_tangent C G D H'
    (fun _ : Unit => referencePlanar_flowMark D p g ht) hi j ε δ (le_of_lt hδ)
    hf.δε hf.εbound hb hf.step hf.norm hf.reserve hf.trim hf.localBound hf.small

end TiltedIsing.Impl.RG
