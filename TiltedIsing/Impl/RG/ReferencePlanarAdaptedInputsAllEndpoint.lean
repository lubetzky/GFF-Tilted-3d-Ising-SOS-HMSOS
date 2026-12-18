-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedInputsJoint
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroJointEndpoint

/-! # Adapted identification from the width endpoint

The joint cutoff and difference bounds supply the frame endpoint at every rescaled coupling in the disc. The transported weighted budget remains an explicit input.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The frame convergence field follows from the joint bounds and cutoff
comparison, at nonzero rescaled coupling. -/
theorem referencePlanar_adaptedInputs_of_jointBounds_endpoint_all
    [JetSamplingKernel]
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants)
    (s Δ κ ε ρ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (budget : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hc : ∀ ω, c ω ≠ 0)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass (s / Real.sqrt Δ) 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hdiff : ∀ N, referencePlanar_widthNormalizedCutoffDifference
      (s / Real.sqrt Δ) 0 (N+1) N κ ε ρ γ ≤ 2*B*(3/4 : ℝ≥0∞)^N)
    (hg : ‖g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true)‖ₑ * γ⁻¹ < 1)
    (hb : ∀ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
        MeasurableSet S → Filter.Tendsto
          (fun N => referenceUV_sumCoefficients
            (fun n => (g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
              (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
              (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
            (referencePlanar_adaptedFrame_summable_of_jointBound s Δ κ ε ρ A c g
              hs hΔ hκ hε hsmall γ B hγ hγt hBt hB hg f hf α N) S)
          Filter.atTop (nhds (W f α S))) →
      (referencePlanar_physicalAdaptedMark D p (fun f α =>
        (((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
          (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W f α)).normAt
        C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal budget) :
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      AdaptedIdentificationInputs D p C s Δ A c g (fun f α =>
        (((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
          (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W f α)
        W budget := by
  obtain ⟨W, hW⟩ := referencePlanar_widthFrame_endpoint_all_of_jointBounds
    (s / Real.sqrt Δ) κ ε ρ (div_pos hs (Real.sqrt_pos.2 hΔ)) hκ hε hρ
    hsmall γ B hγ hγt hBt hB hdiff _ hg
  exact ⟨W, referencePlanar_adaptedInputs_of_jointBound D p C s Δ κ ε ρ A c g W budget
    hs hΔ hc hκ hε hsmall γ B hγ hγt hBt hB hg hW (hb W hW)⟩

end TiltedIsing.Impl.RG
