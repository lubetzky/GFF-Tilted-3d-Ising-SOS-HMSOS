-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassSpatialReadout
import all TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import Mathlib.Tactic

/-! # Connected S5 coupling orders on the spatial carrier

§5.7.1 [`sec:sharp-source-flow`]. Both the marked moment and its vacuum subtraction
use the same `s₀ L` torus. The ordinary signed vacuum and the marked
two-leg projection are transported before forming the formal quotient.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- The two-leg spatial Fourier readout in the transported units of S5.
The cutoff test uses the equivalent S5 retained-mode set. -/
@[expose] noncomputable def o4SpatialBilinearReadout
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (a : O4SourceLabel) (n : ℤ × ℤ)
    (X : Algebra (Fintype.card (ReferenceDensityTorusFieldMode
      (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N))) : ℂ := by
  classical
  let b := o4UVRadius D N
  let d := Fintype.card (ReferenceDensityTorusFieldMode
    (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N)
  let E : Fin (irDim b L) ≃ Fin d := o4SpatialUVModeEquiv D N L hL
  exact if hn : n ∈ irModes b L then
    let i := E (irEquiv b L (⟨n,hn⟩,a.2))
    let j := E (irEquiv b L (⟨n,hn⟩,a.1))
    let p : Fin (2*d) := i.castLE (by omega)
    let t : Fin (2*d) := ⟨d + j.val, by omega⟩
    (((D.shell.dStar.val * L : ℝ) : ℂ)^2) * (monomialBasis _).coord {p,t} X
  else 0

/-- Every positive or zero coupling order of the actual connected mass
series is the formal vacuum quotient of the marked spatial moments. -/
theorem o4GaussianUVMassConnectedSeries_eq_spatial (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (hΔ : 0 < o4Det D)
    (N : ℕ) (L : ℝ) (hL : 0 < L) (a : O4SourceLabel) :
    let S := D.shell.dStar.val * L
    let hS := mul_pos D.shell.dStar.property hL
    let C := -referenceUV_bandCovariance S hS 0 N N
    let b := o4UVRadius D N
    let U := referenceDensityTorusInteraction S hS N ((1 / o4Det D : ℝ) : ℂ)
      (o4SpatialGaussianFourier D L hL hΔ)
    let J := ((S : ℂ)^2) • referenceUV_bilinearFourier S hS N
      (o4SpatialChirality a.2) (o4SpatialChirality a.1) 0
    let V := PowerSeries.mk fun k => if k < 4 * irDim b L + 2 then
      (k.factorial : ℂ)⁻¹ * ExteriorAlgebra.algebraMapInv
        (externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k))) else 0
    let M := PowerSeries.mk fun k => if k < 4 * irDim b L + 1 then
      let X := externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k * J))
      let read := fun n => o4SpatialBilinearReadout D N L hL a n X
      (k.factorial : ℂ)⁻¹ *
        ((read (0,0) + read (-1,0) + read (0,-1) + read (-1,-1))/4)
      else 0
    o4GaussianUVMassConnectedSeries D N L a = V⁻¹ * M := by
  classical
  intro S hS C b U J V M
  have hV : o4GaussianUVVacuumSeries D N L = V := by
    apply PowerSeries.ext
    intro k
    simp only [V, o4GaussianUVVacuumSeries, PowerSeries.coeff_mk, ← map_pow]
    rw [o4GaussianUVVacuumMoment_eq_spatial D hχ hΔ 1 N L hL k]
  have hM : o4GaussianUVMassMomentSeries D N L a = M := by
    apply PowerSeries.ext
    intro k
    have h (n : ℤ × ℤ) :
        o4BilinearModeReadout b L (partialWick (o4GaussianUVCovariance D N L)
          (substitute (o4GaussianVertex D 1 N L ^ k * o4UnitBilinear b L a))) n a =
        o4SpatialBilinearReadout D N L hL a n
          (externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k * J))) := by
      by_cases hn : n ∈ irModes b L
      · unfold o4SpatialBilinearReadout
        rw [dite_eq_left hn]
        exact o4GaussianUVBilinearMoment_readout_eq_spatial D hχ hΔ 1 N L hL a a k n hn
      · simp only [o4BilinearModeReadout, o4SpatialBilinearReadout, b, dite_eq_right hn]
    simp only [b] at h
    simp only [M, o4GaussianUVMassMomentSeries, PowerSeries.coeff_mk, ← map_pow, ← map_mul,
      o4CenteredBilinearFunctional_apply, b, h]
  rw [o4GaussianUVMassConnectedSeries, hV, hM]

end TiltedIsing.Impl.RG
