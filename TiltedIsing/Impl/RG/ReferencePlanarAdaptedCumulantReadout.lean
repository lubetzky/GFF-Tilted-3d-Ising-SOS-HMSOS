-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedConnectedCumulant
public import TiltedIsing.Impl.RG.ReferenceUVTorusQuadraticTracePairing
import Mathlib.Tactic

/-! # Finite-shell connected coefficient and spatial readout

For the identity external substitution, the singleton-shell connected
coefficient has the same exterior-coordinate readout as the restored spatial
coefficient. The factor `r + 1` records the coupling derivative.
This finite-torus identity does not assert a planar endpoint identification.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped FirstSourceGaussianBanach

/-- Identity external substitution is the diagonal field map. -/
theorem referencePlanar_externalSubstitution_id (d : ℕ) :
    referenceUV_externalSubstitution (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) =
      ExteriorAlgebra.map (diracFieldDiagonal d) := by
  apply congrArg ExteriorAlgebra.map
  ext x <;> simp [diracFieldDiagonal]

/-- The finite-shell connected logarithm and the restored spatial measure
have the same exterior coordinate, with their coupling factorials matched. -/
theorem referencePlanar_singletonConnected_spatialReadout
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (u : Finset (Fin (2 * Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (j : Fin u.card ⊕ Fin 0) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) β M h n j]) =
      (↑(r+1) : ℂ) * (monomialBasis d).coord u
        (diracSuccessiveConnectedCoefficient [C] V (r+1)) := by
  intro d Q T C V
  have hread := referenceUV_torusRestoredZeroSource_couplingDerivative_readout
    r L hL M h n v hv hev (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) u j
  dsimp only at hread
  simp only [LinearMap.id_apply] at hread
  dsimp only [T, Q, C, V] at ⊢
  rw [hread, referencePlanar_singletonConnected_eq_cumulant]
  rw [← referencePlanar_externalSubstitution_id]
  simp only [map_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show r+1 ≠ 0 by omega)
  have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

/-- When the torus potential has the GMT20 Gaussian Fourier coefficients,
the same spatial readout carries the physical coupling and field
normalization to the full connected order. -/
theorem referencePlanar_gmt20_singletonConnected_spatialReadout_of_fourier
    (P : TiltedIsing.Impl.Reference.GMT20Parameters) (lam : ℝ)
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (hfourier : ∀ p, referenceUV_potentialFourier L v p = gaussianWeight L p)
    (u : Finset (Fin (2 * Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (j : Fin u.card ⊕ Fin 0) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
    ((lam * P.Z^2 : ℝ) : ℂ)^(r+1) * ((↑(r+1) : ℂ) *
      (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) β M h n j])) =
      (↑(r+1) : ℂ) * (monomialBasis d).coord u
        (diracSuccessiveConnectedCoefficient [C] (gmt20WardInteraction (P.toWard lam) L hL M) (r+1)) := by
  intro d Q T C
  have hvtx : referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v) =
      carrierQuarticForm hL M := by
    simpa using referenceDensityTorusInteraction_eq_carrierQuarticForm hL M 1
      (referenceUV_potentialFourier L v) hfourier
  have H := referencePlanar_singletonConnected_spatialReadout r L hL M h n v hv hev u j
  dsimp only at H
  rw [hvtx] at H
  dsimp only [T, Q, C] at ⊢
  calc
    _ = ((lam * P.Z^2 : ℝ) : ℂ)^(r+1) * ((↑(r+1) : ℂ) *
        (monomialBasis d).coord u (diracSuccessiveConnectedCoefficient
          [-referenceUV_bandCovariance L hL h (h + (n : ℤ)) M] (carrierQuarticForm hL M) (r+1))) :=
      congrArg (fun z : ℂ => ((lam * P.Z^2 : ℝ) : ℂ)^(r+1) * z) H
    _ = _ := by
      rw [gmt20WardInteraction_toWard_eq hL M P lam, referencePlanar_successiveConnected_smul]
      simp only [map_smul, smul_eq_mul]
      ring

end TiltedIsing.Impl.RG
