-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCumulantReadout
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import TiltedIsing.Impl.RG.SharpTwoEdgeWardTorusFourier
import Mathlib.Tactic

/-! # Fourier coefficients of the actual periodized reference Gaussian -/

public section
open MeasureTheory
open scoped Real
namespace TiltedIsing.Impl.RG
open Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters

/-- The two constructions of the one-dimensional Gaussian periodization agree. -/
theorem referenceUV_theta_eq_periodizedGaussianOne (L t : ℝ) :
    referenceUV_theta L t = periodizedGaussianOne L t := by
  rfl

/-- The one-dimensional Fourier integral in the unnormalized Haar convention. -/
theorem referenceUV_thetaCircle_fourier_integral (L : ℝ) [Fact (0 < L)] (b : ℤ) :
    (∫ z : AddCircle L, (referenceUV_thetaCircle L z : ℂ) * fourier (-b) z) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi / L * b : ℝ) : ℂ) ^ 2 / 4) := by
  rw [← AddCircle.intervalIntegral_preimage L 0]
  simp only [zero_add, referenceUV_thetaCircle_coe, referenceUV_theta_eq_periodizedGaussianOne]
  have heq : ∀ t : ℝ, fourier (-b) (t : AddCircle L) = circleCharacter L (-b) t := by
    intro t
    rw [fourier_coe_apply]
    unfold circleCharacter
    congr 1
    push_cast
    ring
  simp_rw [heq]
  exact intervalIntegral_periodizedGaussianOne_mul (Fact.out : 0 < L) b

/-- The Fourier coefficient of the actual periodized unit Gaussian. -/
theorem referenceUV_gaussianTorusPotential_fourier (L : ℝ) [Fact (0 < L)] (p : ℤ × ℤ) :
    referenceUV_potentialFourier L (referenceUV_gaussianTorusPotential L) p =
      gaussianWeight L p := by
  unfold referenceUV_potentialFourier referenceUV_gaussianTorusPotential referenceUV_densityPhase
  have hfun : (fun z : ReferenceUVSquareTorus L =>
      ((Real.pi⁻¹ * referenceUV_thetaCircle L z.1 * referenceUV_thetaCircle L z.2 : ℝ) : ℂ) *
        (fourier (-p.1) z.1 * fourier (-p.2) z.2)) =
      (fun z : AddCircle L × AddCircle L =>
        (Real.pi : ℂ)⁻¹ * (((referenceUV_thetaCircle L z.1 : ℂ) * fourier (-p.1) z.1) *
          ((referenceUV_thetaCircle L z.2 : ℂ) * fourier (-p.2) z.2))) := by
    funext z
    push_cast
    ring
  rw [hfun, integral_const_mul]
  change (Real.pi : ℂ)⁻¹ * (∫ z : AddCircle L × AddCircle L,
    ((referenceUV_thetaCircle L z.1 : ℂ) * fourier (-p.1) z.1) *
    ((referenceUV_thetaCircle L z.2 : ℂ) * fourier (-p.2) z.2)
    ∂(volume : Measure (AddCircle L)).prod volume) = _
  rw [integral_prod_mul (fun z : AddCircle L => (referenceUV_thetaCircle L z : ℂ) * fourier (-p.1) z)
    (fun z : AddCircle L => (referenceUV_thetaCircle L z : ℂ) * fourier (-p.2) z),
    referenceUV_thetaCircle_fourier_integral,
    referenceUV_thetaCircle_fourier_integral]
  unfold gaussianWeight
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hp]
    norm_num
  calc
    _ = ((Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        (Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
        (Complex.exp (-((2 * Real.pi / L * p.1 : ℝ) : ℂ) ^ 2 / 4) *
         Complex.exp (-((2 * Real.pi / L * p.2 : ℝ) : ℂ) ^ 2 / 4)) := by ring
    _ = _ := by rw [hs, inv_mul_cancel₀ hp, one_mul]

/-- The GMT20 connected readout for the actual periodized unit Gaussian. -/
theorem referencePlanar_gmt20_singletonConnected_spatialReadout_gaussian
    (P : TiltedIsing.Impl.Reference.GMT20Parameters) (lam : ℝ)
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hside : 1 ≤ L)
    (u : Finset (Fin (2 * Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (j : Fin u.card ⊕ Fin 0) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
    ((lam * P.Z^2 : ℝ) : ℂ)^(r+1) * ((↑(r+1) : ℂ) *
      (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r+1) L hL (referenceUV_gaussianTorusPotential L) (Fin.elim0 : Fin 0 → Bool) β M h n j])) =
      (↑(r+1) : ℂ) * (monomialBasis d).coord u
        (diracSuccessiveConnectedCoefficient [C] (gmt20WardInteraction (P.toWard lam) L hL M) (r+1)) := by
  obtain ⟨vInf, v₁, v₂, _, _, _, hv⟩ := referenceUV_gaussianTorusPotential_bounds 0 le_rfl
  exact referencePlanar_gmt20_singletonConnected_spatialReadout_of_fourier P lam r L hL M h n
    (referenceUV_gaussianTorusPotential L) (hv L hside).continuous (hv L hside).even
    (referenceUV_gaussianTorusPotential_fourier L) u j

end TiltedIsing.Impl.RG
