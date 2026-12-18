-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartPairing
public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Fourier transform of the checkerboard line

The map from the physical momentum to cell momentum in the common
black Fourier convention is `p ↦ (−p₁−p₂, −p₁+p₂)`. Its absolute
Jacobian is two. This cancels the factor of two in the charged
Majorana covariance.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped InnerProductSpace

private noncomputable def chartCellFourierEquiv : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := -(p.1 + p.2, p.1 - p.2)
  invFun q := -chartCellMomentum q
  left_inv p := by apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  right_inv q := by apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold chartCellMomentum; fun_prop

private theorem chartCellFourier_map_volume :
    Measure.map chartCellFourierEquiv volume = ENNReal.ofReal (1 / 2 : ℝ) • volume := by
  let B := Module.Basis.finTwoProd ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; -1, 1]
  let T := Matrix.toLin B B M
  have hM : M.det = -2 := by norm_num [M, Matrix.det_fin_two]
  have hdet : LinearMap.det T = -2 := by
    rw [← LinearMap.det_toMatrix B]
    simpa [T] using hM
  have hT : (T : (ℝ × ℝ) → (ℝ × ℝ)) = chartCellFourierEquiv := by
    funext p
    rw [show T = Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        !![-1, -1; -1, 1] by rfl, Matrix.toLin_finTwoProd_apply]
    apply Prod.ext <;> dsimp [chartCellFourierEquiv] <;> ring
  rw [← hT, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (hdet.trans_ne (by norm_num)),
    hdet]
  congr 1
  norm_num

private theorem chartCellFourier_integral (f : (ℝ × ℝ) → ℂ) :
    (∫ p : ℝ × ℝ, f (-(p.1 + p.2, p.1 - p.2))) = (1 / 2 : ℂ) * ∫ q, f q := by
  calc
    _ = ∫ q, f q ∂Measure.map chartCellFourierEquiv volume :=
      (integral_map_equiv chartCellFourierEquiv.toMeasurableEquiv f).symm
    _ = _ := by
      rw [chartCellFourier_map_volume, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num)]
      simp [Complex.real_smul]

private theorem chartCellShellPhase (ω : Fin 2) (q : ℂ) (x : Position) :
    jetShellPhase (jetBlackLabel ω) q (jetShellSite x) = positionCharacter (q.re, q.im) x := by
  fin_cases ω <;> simp [jetShellPhase, jetShellSite, jetBlackLabel, jetLabelSign,
    positionCharacter, RCLike.inner_apply', Complex.mul_re] <;> ring_nf

/-- In every undifferentiated black–white row, the common shell pairing
with the folded multiplier is exactly the native charge covariance on
the two physical representatives. There is no extra covariance half. -/
theorem chartCellPairing_eq_plane (j : ℕ) (z : ℂ) (ω : Fin 2) (x y : Position) :
    jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (chartCellMultiplier j z w)))
        ((jetBlackLabel ω, JetMultiIndex.zero), x)
        ((jetWhiteLabel ω, JetMultiIndex.zero), y) =
      chartChargeCovariance j z (jetBlackLabel ω) (jetWhiteLabel ω)
        (chartCellSite 0 x) (chartCellSite 1 y) := by
  have hc : (jetBlackLabel ω).val % 2 = 0 ∧ (jetWhiteLabel ω).val % 2 = 1 ∧
      infraredLabelFlavor (jetBlackLabel ω) = infraredLabelFlavor (jetWhiteLabel ω) := by
    fin_cases ω <;> decide
  have hw : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> decide
  rw [chartCellCovariance_phase, jetKernelOneStepShellPairing, if_pos hc, hw,
    jetShellMultiplierJets, chartCellFourier_integral
      (fun q => positionCharacter q (x - y) * chartCellMultiplier j z ω q)]
  simp only [jetLegMultiplier_zero, mul_one, chartCellShellPhase, jetShellInverseDensity, one_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have he := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun q => positionCharacter q (x - y) *
      (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * chartCellMultiplier j z ω q))
  simp only [Complex.measurableEquivRealProd_apply] at he
  rw [he]
  simp_rw [mul_left_comm (positionCharacter _ _), integral_const_mul]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
