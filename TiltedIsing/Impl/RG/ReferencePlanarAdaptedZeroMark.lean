-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedInputsAllEndpoint

/-! # Zero physical adapted mark

Sampling and trimming the zero endpoint yields the zero jet kernel. -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The physical mark of the zero endpoint is zero. -/
theorem referencePlanar_physicalAdaptedMark_zero [JetSamplingKernel]
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) :
    referencePlanar_physicalAdaptedMark D p (fun _ _ => 0) = JetKernel.zero p := by
  have he : referencePlanar_endpointMarks (fun _ _ => 0) = (fun _ _ => 0) := by
    funext n α
    cases n with
    | zero => rfl
    | succ n =>
      simp [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure]
  have hs : referencePlanar_sampledKernel p
      (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)) (fun _ _ => 0) =
      JetKernel.zero p := by
    apply JetKernel.ofRelative_eq_zero
    intro n a y
    simp [referencePlanar_markRelative, referencePlanar_sampledValue]
  unfold referencePlanar_physicalAdaptedMark referencePlanar_initialMark
  rw [he, hs]
  exact (show (JetKernel.zero p).IsIrrelevant from
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).trim_eq D 0

/-- At zero coupling, the joint bounds supply the entire identification
bundle with any nonnegative budget. -/
theorem referencePlanar_adaptedInputs_zero_of_jointBounds
    [JetSamplingKernel]
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants)
    (s Δ κ ε ρ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ)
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
    (hbudget : 0 ≤ budget) :
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      AdaptedIdentificationInputs D p C s Δ A c 0 (fun _ _ => 0) W budget := by
  have hg : ‖(0 : ℂ) * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true)‖ₑ * γ⁻¹ < 1 := by simp
  obtain ⟨W, hW⟩ := referencePlanar_adaptedInputs_of_jointBounds_endpoint_all
    D p C s Δ κ ε ρ A c 0 budget hs hΔ hc hκ hε hρ hsmall γ B hγ hγt hBt hB hdiff hg (by
      intro W hW
      simp only [mul_zero, zero_mul, zero_smul]
      rw [referencePlanar_physicalAdaptedMark_zero, JetKernel.zero_normAt]
      exact zero_le)
  exact ⟨W, by simpa only [mul_zero, zero_mul, zero_smul] using hW⟩

end TiltedIsing.Impl.RG
