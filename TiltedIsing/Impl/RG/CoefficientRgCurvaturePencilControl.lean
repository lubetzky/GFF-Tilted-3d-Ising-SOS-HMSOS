-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvexControl
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvex
import Mathlib.Tactic

/-! # A complex disc for the signed curvature pencil -/

public section

namespace TiltedIsing.Impl.RG

/-- The interpolation between the actual reference and ordinary shells
is the perturbation by their signed difference. Around any real
interpolation point it has a common line and Gram certificate on the
complex disc of radius `1 / (2 * d)`, where `d` is the relative
curvature (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem sourceRGShellPairing_curvaturePencil_control_of_signedBounds
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C Γ d : ℝ}
    {g g₀ : Fin 2 → ℝ × ℝ → ℂ} (hd : 0 < d) (hdsmall : d ≤ 1 / 2)
    (h₀ : SourceRGShellBounds D j κ C Γ g₀)
    (hΔ : SourceRGShellBounds D j κ (d * C) (d * Γ) (fun w q => g w q - g₀ w q))
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (θ : ℂ) (hθ : ‖θ‖ ≤ (2 * d)⁻¹) :
    Nonempty (JetKernelTreeShellControl
      (jetPropagatorMarkConvex (sourceRGShellPairing D g₀) (sourceRGShellPairing D g)
        ((t : ℂ) + θ)) κ (infraredScale D.shell j) (2 * C) (2 * Γ)) := by
  let R := sourceRGShellPairing D g₀
  let F := sourceRGShellPairing D g
  let Δ := sourceRGShellPairing D (fun w q => g w q - g₀ w q)
  have he : F = R.perturb Δ 1 := sourceRGShellPairing_eq_curvaturePencil_of_bounds g g₀ h₀ hΔ
  have hp : jetPropagatorMarkConvex R F ((t : ℂ) + θ) = R.perturb Δ ((t : ℂ) + θ) := by
    apply jetPropagatorMark_pairing_ext
    funext l m
    rw [jetPropagatorMarkConvex_value, he]
    simp only [JetKernelOneStepPairingData.perturb, one_mul]
    ring
  have hn : ‖(t : ℂ) + θ‖ ≤ d⁻¹ := by
    have htNorm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    refine (norm_add_le _ _).trans ((add_le_add htNorm hθ).trans ?_)
    rw [← one_div (2 * d), ← one_div d]
    apply (le_div_iff₀ hd).mpr
    have heq : (1 / (2 * d)) * d = (1 / 2 : ℝ) := by field_simp
    rw [add_mul, one_mul, heq]
    linarith
  obtain ⟨S⟩ := h₀.1.2
  obtain ⟨T⟩ := hΔ.1.2
  rw [hp]
  exact ⟨S.perturb T hd _ hn⟩

end TiltedIsing.Impl.RG
