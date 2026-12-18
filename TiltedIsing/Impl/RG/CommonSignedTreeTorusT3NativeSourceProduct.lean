-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceAugmentation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedBerezin
import Mathlib.Tactic

/-! # Absolute comparison of the two four-field Berezin integrals -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceProductContinuousSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance nativeSourceProductBerezinNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

local instance nativeSourceProductTopRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

/-- An absolute product comparison on two arrays with the same raw signed
prefactor. The only normalization is by the empty-source augmentation.
The tiny exponent includes the scalar comparison and all four-field terms. -/
theorem physicalT3_sourceProductError_of_exponents
    {T : RGTorusShape} {D : Transfer.FourierTorus → ℂ} {Δ raw Z Z₀ S ε : ℂ}
    {W W₀ : Algebra 2} {Cp M B K : ℝ}
    (hK : 0 ≤ K)
    (hEven : GrassmannEven W) (hEven₀ : GrassmannEven W₀)
    (hAug₀ : grassmannScalarPart 2 W₀ ≠ 0)
    (hAug : grassmannScalarPart 2 W = grassmannScalarPart 2 W₀ * Complex.exp (S + ε))
    (hZ : Z = raw * berezin 2 W) (hZ₀ : Z₀ = raw * berezin 2 W₀)
    (hPrefactor : PhysicalT3NativePrefactorBound T D Δ (raw * grassmannScalarPart 2 W₀) Cp)
    (hS : ‖S‖ ≤ M) (hW₀ : ‖physicalT3SourceStoppedAction W₀‖ ≤ B)
    (hSmall : ‖ε‖ + ‖physicalT3SourceStoppedAction W - physicalT3SourceStoppedAction W₀‖ ≤
      K * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)) :
    ‖Z - Complex.exp S * Z₀‖ ≤
      (Cp * (Real.exp (M + B + K + K) * ‖(berezin 2).toContinuousLinearMap‖ * (K + K))) *
        (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ := by
  let aug₀ := grassmannScalarPart 2 W₀
  let P := raw * aug₀
  let H₀ := physicalT3SourceStoppedAction W₀
  let H := physicalT3SourceStoppedAction W
  let e := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  have he : 0 ≤ e := by positivity
  have he₁ : e ≤ 1 := by
    have hn : (1 : ℝ) ≤ T.scale := by exact_mod_cast T.scale.pos
    exact (Real.rpow_le_rpow_of_exponent_le hn (show -(1 / 2 : ℝ) ≤ 0 by norm_num)).trans_eq
      (Real.rpow_zero _)
  have hn : grassmannScalarPart 2 W ≠ 0 := by
    rw [hAug]
    exact mul_ne_zero hAug₀ (Complex.exp_ne_zero _)
  have hW : W = (aug₀ * Complex.exp (S + ε)) • NormedSpace.exp H := by
    rw [physicalT3_sourceStoppedAction_exp hEven hn]
    change W = (grassmannScalarPart 2 W₀ * Complex.exp (S + ε)) • ((grassmannScalarPart 2 W)⁻¹ • W)
    rw [← hAug, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hW₀' : W₀ = aug₀ • NormedSpace.exp H₀ := by
    rw [physicalT3_sourceStoppedAction_exp hEven₀ hAug₀]
    change W₀ = (grassmannScalarPart 2 W₀) • ((grassmannScalarPart 2 W₀)⁻¹ • W₀)
    rw [smul_smul, mul_inv_cancel₀ hAug₀, one_smul]
  have hz : Z = P * Complex.exp (S + ε) * berezin 2 (NormedSpace.exp (H₀ + (H - H₀))) := by
    dsimp only [P]
    rw [hZ, hW, map_smul, smul_eq_mul, show H₀ + (H - H₀) = H by abel]
    ring
  have hz₀ : Z₀ = P * berezin 2 (NormedSpace.exp H₀) := by
    dsimp only [P]
    rw [hZ₀, hW₀', map_smul, smul_eq_mul, mul_assoc]
  rw [hz, hz₀]
  have hs₁ : ‖ε‖ ≤ K * e := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hSmall
  have hs₂ : ‖H - H₀‖ ≤ K * e := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hSmall
  refine (hmsosStoppedBerezin_sub_le_of_remainders P S ε H₀ (H - H₀)
    (physicalT3_sourceStoppedAction_even hEven₀) he he₁ hW₀ hS hK hs₁ hK hs₂).trans ?_
  calc
    _ ≤ (Cp * hmsosCanonicalSourceNormalization T D Δ) *
        (Real.exp (M + B + K + K) * ‖(berezin 2).toContinuousLinearMap‖ * (K + K)) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrefactor
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) (add_nonneg hK hK))) he
    _ = _ := by dsimp [e]; ring

end

end TiltedIsing.Impl.RG.Packet3
