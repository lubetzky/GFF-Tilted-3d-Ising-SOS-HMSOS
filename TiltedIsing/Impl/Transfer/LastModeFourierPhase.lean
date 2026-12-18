-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import TiltedIsing.Impl.RG.TorusFirstStepQuadraticBridge

/-! # Unit phase of the actual site-to-Fourier Berezin change -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG

private theorem lastMode_fourierReindex_dot {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f g : ι → ℂ) :
    dotProduct (torusFirstStepFunctionReindex e f) (torusFirstStepFunctionReindex e g) =
      dotProduct f g :=
  Equiv.sum_comp e.symm (fun i => f i * g i)

private theorem lastMode_fourierDual_dot (T : RGTorusShape)
    (f g : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) :
    dotProduct (torusFirstStepModeFourierDualEquiv T f)
      (torusFirstStepModeFourierEquiv T g) = dotProduct f g := by
  classical
  let F := torusFirstStepModeFourierEquiv T
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let Χ := AddChar Q ℂ
  let DQ := dotProductEquiv ℂ Q
  let DX := dotProductEquiv ℂ Χ
  have h : DX (torusFirstStepModeFourierDualEquiv T f) = F.symm.dualMap (DQ f) := by
    change DX (DX.symm (F.symm.dualMap (DQ f))) = _
    exact DX.apply_symm_apply _
  change DX (torusFirstStepModeFourierDualEquiv T f) (F g) = DQ f g
  rw [h, LinearEquiv.dualMap_apply, F.symm_apply_apply]

private theorem lastMode_gaugedFourier_dot (T : RGTorusShape) (y : Fin 3 → ℂ)
    (f g : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) :
    dotProduct (torusFirstStepBlackFourierCoordinates T f)
        (torusFirstStepWhiteFourierCoordinates T y g) =
      torusFirstStepModeGauge y * dotProduct f
        (torusFirstStepFunctionReindex
          ((torusFirstStepWhiteModeIndex T).symm.trans (torusFirstStepBlackModeIndex T)) g) := by
  let black := torusFirstStepBlackModeIndex T
  let white := torusFirstStepWhiteModeIndex T
  let modes := torusFirstStepCharacterModeIndex T
  let p := torusFirstStepModeGauge y
  let B := torusFirstStepFunctionReindex black.symm f
  let W := torusFirstStepFunctionReindex white.symm g
  change dotProduct (torusFirstStepFunctionReindex modes (torusFirstStepModeFourierEquiv T B))
    (p • torusFirstStepFunctionReindex modes (torusFirstStepModeFourierDualEquiv T W)) = _
  rw [dotProduct_smul, lastMode_fourierReindex_dot, dotProduct_comm,
    lastMode_fourierDual_dot, dotProduct_comm]
  congr 1
  have h := lastMode_fourierReindex_dot black
    (torusFirstStepFunctionReindex black.symm f) (torusFirstStepFunctionReindex white.symm g)
  change dotProduct (fun j => f (black (black.symm j))) (fun j => g (white (black.symm j))) =
    dotProduct B W at h
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The Fourier Jacobian of the actual first convolution has unit modulus.
The dual Fourier factors cancel and the white-coordinate shift contributes
a permutation sign and the unit-modulus gauge (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_fourierJacobian_norm (T : RGTorusShape) (y : Fin 3 → ℂ) :
    ‖torusFirstStepConvolutionFourierJacobian T y‖ = 1 := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let basis := Pi.basisFun ℂ (Fin n)
  let black := torusFirstStepBlackFourierCoordinates T
  let white := torusFirstStepWhiteFourierCoordinates T y
  let B := LinearMap.toMatrix basis basis black.toLinearMap
  let W := LinearMap.toMatrix basis basis white.toLinearMap
  let π := (torusFirstStepWhiteModeIndex T).symm.trans (torusFirstStepBlackModeIndex T)
  let p := torusFirstStepModeGauge y
  have hmatrix : B.transpose * W =
      p • (1 : Matrix (Fin n) (Fin n) ℂ).submatrix π.symm id := by
    ext i j
    have h := lastMode_gaugedFourier_dot T y (Pi.single i 1) (Pi.single j 1)
    change dotProduct (black (Pi.single i 1)) (white (Pi.single j 1)) =
      p * dotProduct (Pi.single i 1) (torusFirstStepFunctionReindex π (Pi.single j 1)) at h
    simp only [B, W, basis, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.coe_coe]
    rw [← dotProduct, h]
    simp [Matrix.one_apply, torusFirstStepFunctionReindex, Pi.single_apply, eq_comm]
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_permute,
    Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hp : ‖p‖ = 1 := by
    dsimp only [p]
    rw [torusFirstStepModeGauge]
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hsign : ‖(Equiv.Perm.sign π.symm : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h | h <;> simp [h]
  have hnorm : ‖B.det * W.det‖ = 1 := by
    rw [hdet, norm_mul, norm_pow, hp, hsign, one_pow, mul_one]
  let color := torusFirstStepGeneratorColorEquiv n
  have he : (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap =
      color.symm.toLinearMap ∘ₗ
        (black.toLinearMap.prodMap white.toLinearMap) ∘ₗ color.toLinearMap := rfl
  have hcolor : LinearMap.det (color.symm.toLinearMap ∘ₗ
        (black.toLinearMap.prodMap white.toLinearMap) ∘ₗ color.toLinearMap) =
      LinearMap.det (black.toLinearMap.prodMap white.toLinearMap) :=
    LinearMap.det_conj _ color.symm
  rw [torusFirstStepConvolutionFourierJacobian, he, hcolor, LinearMap.det_prodMap,
    ← LinearMap.det_toMatrix basis, ← LinearMap.det_toMatrix basis]
  exact hnorm

end TiltedIsing.Impl.Transfer
