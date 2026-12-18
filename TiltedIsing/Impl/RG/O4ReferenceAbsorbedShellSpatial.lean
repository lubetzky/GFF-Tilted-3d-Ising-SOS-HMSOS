-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMarkedShellSpatial
import all TiltedIsing.Impl.RG.O4ReferenceMarkedModeTransport
import Mathlib.Tactic

/-! # The actual absorbed shell multiplier on the torus -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem o4GaussianDispersion_eq_scaled_spatial (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (n : ℤ × ℤ) (ω : Bool) :
    let s := D.shell.dStar.val
    let P := gmt20MatchingParameters D
    P.dispersion (if ω then 1 else -1) (P.modeMomentum L n) =
      (s : ℂ) * referenceDensityShellDispersion ω (referenceDensityShellMomentum (s*L) n) := by
  intro s P
  rw [modeMomentum, dispersion_chart, show P.sqrtDisc = 1 from gmt20MatchingParameters_sqrtDisc D,
    o4Mode_eq_matchingScale_smul s L D.shell.dStar.property hL]
  cases ω <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
      Complex.ofReal_mul] <;> ring

/-- In spatial units the absorbed propagator is the bare annular
propagator times the exact scalar absorption factor. At a fixed
infrared scale, the symbol depends on the UV depth only through
the supplied scalar (z). -/
theorem o4GaussianAbsorbedModeCovariance_eq_spatial
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (L : ℝ) (hL : 0 < L) (z : ℂ) (n : ℤ × ℤ) (ω : Bool) :
    let s := D.shell.dStar.val
    let S := s*L
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    (s : ℂ)^3 * ((L : ℂ)^2 * P.absorbedShell b (N+j) z (adaptedMode L n) /
      P.dispersion (if ω then 1 else -1) (P.modeMomentum L n)) =
      (S : ℂ)^2 * referenceDensityShellPropagator S (-(j : ℤ)) ω n *
        ((1+z)/(1+z*(referenceDensityScaleCutoff S (-(j : ℤ)) n : ℂ))) := by
  intro s S b P
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  have hcut₁ : P.irCutoff b (N+j) (adaptedMode L n) =
      referenceDensityScaleCutoff S (-(j : ℤ)) n := by
    rw [o4GaussianCutoff_eq_scaleCutoff_of_profile D hχ L hL]
    congr 1
    omega
  have hcut₂ : P.irCutoff b (N+j+1) (adaptedMode L n) =
      referenceDensityScaleCutoff S (-(j : ℤ)-1) n := by
    rw [o4GaussianCutoff_eq_scaleCutoff_of_profile D hχ L hL]
    congr 1
    omega
  have hdisp : P.dispersion (if ω then 1 else -1) (P.modeMomentum L n) =
      (s : ℂ) * referenceDensityShellDispersion ω (referenceDensityShellMomentum S n) :=
    o4GaussianDispersion_eq_scaled_spatial D L hL n ω
  unfold absorbedShell irShell referenceDensityShellPropagator referenceDensityShellCutoff
  rw [hcut₁, hcut₂, hdisp]
  have hpow : (S : ℂ)^2 = (s : ℂ)^2 * (L : ℂ)^2 := by
    dsimp only [S]
    rw [Complex.ofReal_mul, mul_pow]
  rw [hpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((s : ℂ)^3 * (s : ℂ)⁻¹) *
        (((L : ℂ)^2 *
          (↑(referenceDensityScaleCutoff S (-↑j) n - referenceDensityScaleCutoff S (-↑j-1) n) : ℂ)) *
          (referenceDensityShellDispersion ω (referenceDensityShellMomentum S n))⁻¹ *
          ((1+z)*(1+z*(referenceDensityScaleCutoff S (-↑j) n : ℂ))⁻¹)) := by ring
    _ = _ := by
      rw [show (s : ℂ)^3 * (s : ℂ)⁻¹ = (s : ℂ)^2 by field_simp]
      ring

/-- The spatial Wick matrix of S5 is diagonal on the mode pairs
and uses the shell (h=-j), with its actual scalar absorption factor.
The minus sign is the spatial black–white ordering convention. -/
theorem o4SpatialModeCovariance_absorbed_eq
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (L : ℝ) (hL : 0 < L) (z : ℂ) :
    let S := D.shell.dStar.val * L
    let hS := mul_pos D.shell.dStar.property hL
    let P := gmt20MatchingParameters D
    let c := P.shellCovariance (o4UVRadius D N) L (N+j) z
    o4SpatialModeCovariance D N L hL c =
      Matrix.diagonal (fun i =>
        let a := referenceDensityTorusDecode S hS N i
        (-(S : ℂ)^2) * referenceDensityShellPropagator S (-(j : ℤ)) a.1 a.2.val *
          ((1+z)/(1+z*(referenceDensityScaleCutoff S (-(j : ℤ)) a.2.val : ℂ)))) := by
  intro S hS P c
  let E := o4SpatialUVModeEquiv D N L hL
  unfold o4SpatialModeCovariance
  congr 1
  funext i
  let k := (irEquiv (o4UVRadius D N) L).symm (E.symm i)
  let a := referenceDensityTorusDecode S hS N i
  have h := o4SpatialUVModeEquiv_decode D N L hL (E.symm i)
  change (referenceDensityTorusDecode S hS N (E (E.symm i))).1 = o4SpatialChirality k.2 ∧
    (referenceDensityTorusDecode S hS N (E (E.symm i))).2.val = k.1.val at h
  rw [Equiv.apply_symm_apply] at h
  change a.1 = o4SpatialChirality k.2 ∧ a.2.val = k.1.val at h
  have hw : (if a.1 then 1 else -1 : ℤˣ) = k.2 := by
    rw [h.1]
    exact o4SpatialChirality.left_inv k.2
  have hp := o4GaussianAbsorbedModeCovariance_eq_spatial D hχ N j L hL z k.1.val a.1
  dsimp only at hp
  rw [hw] at hp
  change -((D.shell.dStar.val : ℂ)^3) * c (E.symm i) =
    (-(S : ℂ)^2) * referenceDensityShellPropagator S (-(j : ℤ)) a.1 a.2.val *
      ((1+z)/(1+z*(referenceDensityScaleCutoff S (-(j : ℤ)) a.2.val : ℂ)))
  rw [h.2, neg_mul, neg_mul, neg_mul]
  exact congrArg Neg.neg hp

end TiltedIsing.Impl.RG
