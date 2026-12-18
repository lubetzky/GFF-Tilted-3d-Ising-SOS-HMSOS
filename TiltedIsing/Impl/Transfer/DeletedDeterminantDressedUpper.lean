-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
public import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothedGrid
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGlobalGevrey
import Mathlib.Tactic

/-! # The smoothed-grid estimate for the actual dressed dispersion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Set
open scoped ContDiff

/-- A bound on the first derivative gives the upper comparison to the two
prescribed zeros on the Fourier torus (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_globalUpper_of_fderivBound (P : PhysicalDispersionSetup)
    {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : Differentiable ℝ (physicalDressedDispersion P))
    (hderiv : ∀ k, ‖fderiv ℝ (physicalDressedDispersion P) k‖ ≤ L)
    (hplus : rgDressedFourierDispersion P
      (rgFourierProjection (physicalDispersionPlusCenter P)) = 0)
    (hminus : rgDressedFourierDispersion P
      (rgFourierProjection (physicalDispersionMinusCenter P)) = 0) :
    ∀ q, ‖rgDressedFourierDispersion P q‖ ≤ L *
      min (dist q (rgFourierProjection (physicalDispersionPlusCenter P)))
        (dist q (rgFourierProjection (physicalDispersionMinusCenter P))) := by
  intro q
  let μ := physicalDressedDispersion P
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
  have hu (p : FourierTorus) (hp : p = p₁ ∨ p = p₂) :
      ‖rgDressedFourierDispersion P q‖ ≤ L * dist q p := by
    obtain ⟨x, hx⟩ := rgFourierProjection_surjective p
    obtain ⟨v, hv, hvnorm⟩ := exists_rgFourierProjection_norm_eq_dist q p
    have hxv : rgFourierProjection (x + v) = q := by
      have hadd : rgFourierProjection (x + v) = rgFourierProjection x + rgFourierProjection v := by
        apply Prod.ext <;> simp [rgFourierProjection]
      rw [hadd, hx, hv]
      abel
    have hμzero : μ x = 0 := by
      change physicalDressedDispersion P x = 0
      rw [← rgDressedFourierDispersion_projection P x, hx]
      rcases hp with rfl | rfl
      · exact hplus
      · exact hminus
    have huv : ‖μ (x + v) - μ x‖ ≤ L * ‖(x + v) - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun k _ => hsmooth k) (fun k _ => hderiv k)
        (mem_univ _) (mem_univ _)
    rw [hμzero, sub_zero, add_sub_cancel_left, hvnorm] at huv
    rw [← hxv, rgDressedFourierDispersion_projection]
    simpa only [hxv] using huv
  rw [mul_min_of_nonneg _ _ hL]
  exact le_min (hu p₁ (Or.inl rfl)) (hu p₂ (Or.inr rfl))

/-- The order-one Gevrey jet controls the norm of the dressed dispersion
by the distance to either zero, on the entire Fourier torus. -/
theorem rgDressedFourierDispersion_globalUpper (F : DressedDispersionSourceExactZeroFamily) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (y : DressedSourceParameter F.s₀.1 F.bStar),
        let P := F.physicalSetup y
        let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
        let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
        ∀ q, ‖rgDressedFourierDispersion P q‖ ≤ L * min (dist q p₁) (dist q p₂) := by
  obtain ⟨C, R, hC, hR, hsmooth, hjet⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
  refine ⟨C * R, mul_pos hC hR, fun y => ?_⟩
  have hsetup : dressedSourceFamilySetup F.toSmall y = F.physicalSetup y := rfl
  exact rgDressedFourierDispersion_globalUpper_of_fderivBound (F.physicalSetup y)
    (mul_pos hC hR).le ((hsmooth y).differentiable (by simp))
    (fun k => by simpa [hsetup] using hjet y 1 k)
    ((rgDressedFourierDispersion_zero_iff F y _).2 (Or.inl rfl))
    ((rgDressedFourierDispersion_zero_iff F y _).2 (Or.inr rfl))

/-- For a fixed matched member, the selected-mode subtraction of the
actual dressed determinant is the full smoothed sum plus 2 log N,
up to a weight- and shape-dependent bounded error (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedDeletedGrid_log_eq_smoothed_sum (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (H : ℝ) (hH : 0 < H) :
    let P := F.physicalSetup y
    let D := rgDressedFourierDispersion P
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : ℝ × ℝ) (k₁ k₂ : FourierTorus),
        IsNearestRgMomentum T.basis θ p₁ k₁ →
        IsNearestRgMomentum T.basis θ p₂ k₂ → k₁ ≠ k₂ →
        |Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖ -
          (2 * Real.log (T.scale : ℝ) +
            ∑ k ∈ rgMomentumGrid T.basis θ, rgQuarticLogRegularization
              (T.scale : ℝ)⁻¹ (D k))| ≤ C := by
  intro P D p₁ p₂
  obtain ⟨c, hc, hlo⟩ := rgDressedFourierDispersion_globalLower F y
  obtain ⟨L, hL, hhi⟩ := rgDressedFourierDispersion_globalUpper F
  obtain ⟨C, hC, h⟩ := rgDeletedGrid_log_eq_smoothed_sum_of_comparison hH hc hL.le
  exact ⟨C, hC, fun T hT θ k₁ k₂ h₁ h₂ hne => h T hT θ D p₁ p₂ k₁ k₂ h₁ h₂ hne hlo (hhi y)⟩

end TiltedIsing.Impl.Transfer
end
