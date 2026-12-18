-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityQuarterTurn
public import TiltedIsing.Impl.RG.O4ReferenceMassCouplingSeries
public import TiltedIsing.Impl.RG.O4ReferenceOrdinaryCutoffControl
public import TiltedIsing.Impl.RG.O4ReferenceLaterShellExpansion
public import TiltedIsing.Impl.RG.O4ReferenceMassConnectedTransport
import all TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import Mathlib.Tactic

/-! # The spatial covariance of the marked S5 shell -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- Matrix Fourier units obtained from a covariance on the
S5 mode pairs. The spatial black generator is multiplied by
`-s₀⁻³`, so the covariance carries the inverse factor. -/
@[expose] noncomputable def o4SpatialModeCovariance
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (c : Fin (irDim (o4UVRadius D N) L) → ℂ) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode
      (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N)
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i =>
    -((D.shell.dStar.val : ℂ)^3) * c ((o4SpatialUVModeEquiv D N L hL).symm i)

/-- The change to units commutes with Wick integration for the
actual absorbed shell as well as for the original UV covariance. -/
theorem o4SpatialUVExteriorMap_partialWick_modeCovariance
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (c : Fin (irDim (o4UVRadius D N) L) → ℂ) (X : Alg (irDim (o4UVRadius D N) L)) :
    let A := o4SpatialUVExteriorMap D N L hL
    A (partialWick c (substitute X)) =
      externalCovarianceFunctional (o4SpatialModeCovariance D N L hL c)
        (SiteCluster.diagSub _ (A X)) := by
  classical
  intro A
  unfold A o4SpatialUVExteriorMap
  apply o4FourierExteriorMap_partialWick
  let s : ℂ := D.shell.dStar.val
  let E := o4SpatialUVModeEquiv D N L hL
  have hs : s ^ 3 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne')
  ext i j
  simp only [Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, o4SpatialModeCovariance]
  by_cases h : i = j
  · subst j
    change (-(s^3)⁻¹) * Matrix.diagonal (fun t => -(s^3) * c (E.symm t)) (E i) (E i) = _
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply,
      ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hs, one_mul]
  · change (-(s^3)⁻¹) * Matrix.diagonal (fun t => -(s^3) * c (E.symm t)) (E i) (E j) = _
    rw [Matrix.diagonal_apply_ne _ (fun e => h (E.injective e)), Matrix.diagonal_apply_ne _ h, mul_zero]

/-- The self-contraction of the complete marked block entering S5
is the difference of the spatial Wick integral and the original
block. The two-leg carry has already been subtracted here. -/
theorem o4GaussianShellSelfContraction_eq_spatial
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N j : ℕ)
    (a a' : O4SourceLabel) (L : ℝ) (hL : 0 < L) :
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let z := if j = 0 then 0 else P.scalarRatio (o4GaussianJets D g N j)
    let c := P.shellCovariance b L (N+j) z
    let J := (o4GaussianSourceShellInput D g N j a L).snd
    let Y := o4SpatialUVExteriorMap D N L hL J
    let C := o4SpatialModeCovariance D N L hL c
    let read := fun n => o4SpatialBilinearReadout D N L hL a' n
      (externalCovarianceFunctional C (SiteCluster.diagSub _ Y) - Y)
    o4CenteredBilinearFunctional b L a' (partialWick c (substitute J) - J) =
      (D.shell.dStar.val : ℂ) * ((read (0,0) + read (-1,0) + read (0,-1) + read (-1,-1))/4) := by
  intro b P z c J Y C read
  let X := partialWick c (substitute J) - J
  let A := o4SpatialUVExteriorMap D N L hL
  have hs : (D.shell.dStar.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  have hx : A X = externalCovarianceFunctional C (SiteCluster.diagSub _ Y) - Y := by
    unfold X
    rw [map_sub]
    exact congrArg (· - Y) (o4SpatialUVExteriorMap_partialWick_modeCovariance D N L hL c J)
  have h (n : ℤ × ℤ) :
      read n = (D.shell.dStar.val : ℂ)⁻¹ * o4BilinearModeReadout b L X n a' := by
    change o4SpatialBilinearReadout D N L hL a' n
      (externalCovarianceFunctional C (SiteCluster.diagSub _ Y) - Y) = _
    rw [← hx]
    unfold o4SpatialBilinearReadout
    by_cases hn : n ∈ irModes b L
    · rw [dite_eq_left hn]
      exact o4SpatialUVExteriorMap_readout D N L hL a' n hn X
    · have hn' : n ∉ irModes (o4UVRadius D N) L := hn
      rw [dite_eq_right hn', o4BilinearModeReadout, dite_eq_right hn, mul_zero]
  change o4CenteredBilinearFunctional b L a' X = _
  simp only [o4CenteredBilinearFunctional_apply, h]
  calc
    _ = ((D.shell.dStar.val : ℂ) * (D.shell.dStar.val : ℂ)⁻¹) *
        ((o4BilinearModeReadout b L X (0,0) a' + o4BilinearModeReadout b L X (-1,0) a' +
          o4BilinearModeReadout b L X (0,-1) a' + o4BilinearModeReadout b L X (-1,-1) a')/4) := by
      rw [mul_inv_cancel₀ hs, one_mul]
    _ = _ := by ring

end TiltedIsing.Impl.RG
