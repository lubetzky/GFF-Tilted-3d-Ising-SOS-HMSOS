-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedNonzeroFrameFinite
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameBudget

/-! # Transported endpoint support

The width-frame endpoint support passes to the converted adapted endpoint
through the degree- and label-dependent scalar, including zero coupling.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Joint cutoff bounds and setwise convergence supply the sampler support
for the transported endpoint without an additional support hypothesis. -/
theorem referencePlanar_adaptedConverted_support_of_jointBounds
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (hg : ‖g‖ₑ * γ⁻¹ < 1)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ)
    (hu : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (hl : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
            width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
        atTop (nhds (W f α S))) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure
      (fun f α => z f α • W f α) n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure
        (fun f α => z f α • W f α) n α).variation, x 0 = 0) := by
  apply referencePlanar_adaptedMark_support_of_converted_frame W z
  exact referencePlanar_widthFrame_converted_support_of_jointBounds width κ ε ρ hw hκ hε hρ
    hsmall γ B hγ hγt hBt hB hΔ g hg W hu hl

/-- Extend the retained even-degree endpoint by zero in all other degrees. -/
@[expose] noncomputable def referencePlanar_retainedEndpoint
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (f : ℕ) (α : Fin f → Bool × Bool) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  if 2 ≤ f ∧ Even f then W f α else 0

/-- Zero extension does not change the sampled and trimmed adapted mark,
including after the word-dependent chiral rescaling. -/
theorem referencePlanar_physicalAdaptedMark_retainedEndpoint
    [JetSamplingKernel] (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ) :
    referencePlanar_physicalAdaptedMark D p
      (fun f α => z f α • referencePlanar_retainedEndpoint W f α) =
    referencePlanar_physicalAdaptedMark D p (fun f α => z f α • W f α) := by
  unfold referencePlanar_physicalAdaptedMark
  congr 1
  apply referencePlanar_endpointMarks_eq_of_retained
  intro f hf he α
  simp [referencePlanar_retainedEndpoint, hf, he]

end TiltedIsing.Impl.RG
