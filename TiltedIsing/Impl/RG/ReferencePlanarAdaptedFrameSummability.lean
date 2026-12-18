-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedF57
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite

/-! # Adapted frame series summability

The joint width-family estimate supplies the frame-summability input of
`AdaptedIdentificationInputs` in precisely the retained sectors. -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A uniform finite-cutoff joint bound supplies the frame series required
by the adapted endpoint interface, at the explicitly rescaled coupling. -/
theorem referencePlanar_adaptedFrame_summable_of_jointBound
    (s Δ κ ε ρ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (hs : 0 < s) (hΔ : 0 < Δ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass (s / Real.sqrt Δ) 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hg : ‖g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true)‖ₑ * γ⁻¹ < 1) :
    ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (((g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
        (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
        (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation Set.univ) ≠ ⊤ := by
  intro f hf α N
  have H := referencePlanar_widthSeries_of_jointBound (s / Real.sqrt Δ) κ ε ρ
    (div_pos hs (Real.sqrt_pos.2 hΔ)) hκ hε hsmall γ B hγ hγt hBt N (hB N) f hf α _ hg
  have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
      Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
  dsimp only at H
  rw [hj] at H
  exact H

end TiltedIsing.Impl.RG
