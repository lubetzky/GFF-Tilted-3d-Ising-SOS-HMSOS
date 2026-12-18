-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingSeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # The Gaussian exterior carrier of the signed native receiving series -/

public section

open PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem markedStepLogSeries_comp {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] {m n : ℕ}
    (Ψ : Alg m →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (φ : B →ₐ[ℂ] Alg n)
    (hE : E 1 = 1) (X J : Alg m) :
    let F := (φ.toLinearMap ∘ₗ E) ∘ₗ Ψ.toLinearMap
    let Z := firstSourceExternalMomentSeries E (Ψ X)
    let M := firstSourceExternalMomentSeries (E.comp (LinearMap.mulRight ℂ (Ψ J))) (Ψ X)
    markedStepLogSeries F X J = PowerSeries.map φ.toRingHom (Z.invOfUnit 1 * M) := by
  intro F Z M
  let mapφ := PowerSeries.map φ.toRingHom
  have hZ : firstSourceExternalMomentSeries F X = mapφ Z :=
    externalMomentSeries_comp Ψ E φ X
  have hM : markedStepMomentSeries F X J = mapφ M := by
    ext k
    simp only [markedStepMomentSeries, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
      mapφ, PowerSeries.coeff_map, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, F, M, map_mul, map_pow]
    change _ = φ (_ • _)
    rw [map_smul]
  have hZ₀ : constantCoeff Z = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [Z, firstSourceExternalMomentSeries, hE]
  have hF : F 1 = 1 := by simp [F, hE]
  apply (IsUnit.mul_left_cancel (a := firstSourceExternalMomentSeries F X) ?_)
  · rw [momentSeries_mul_markedStepLogSeries F hF, hM, hZ, ← map_mul,
      ← mul_assoc, mul_invOfUnit Z 1 (by simpa using hZ₀), one_mul]
  · apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hZ, ← coeff_zero_eq_constantCoeff_apply]
    change IsUnit (coeff 0 (PowerSeries.map φ.toRingHom Z))
    rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply, hZ₀, map_one]
    exact isUnit_one

/-- The actual Wick one-mark logarithm, at each ordinary order, is the
embedding of the Gaussian external series for the split exponent. The
same field substitution is applied to the ordinary block and the marked
block before taking the signed ratio. -/
theorem coeff_markedStepLogSeries_partialWick {m : ℕ} (g : Fin m → ℂ) (X J : Alg m) (r : ℕ) :
    let E := externalCovarianceFunctional (Matrix.diagonal g)
    let Z := firstSourceExternalMomentSeries E (splitAlg X)
    let M := firstSourceExternalMomentSeries (E.comp (LinearMap.mulRight ℂ (splitAlg J))) (splitAlg X)
    coeff r (markedStepLogSeries (partialWick g) X J) = phiEmbed (coeff r (Z.invOfUnit 1 * M)) := by
  intro E Z M
  have hE : E 1 = 1 := by
    change externalCovarianceFunctional (Matrix.diagonal g) 1 = 1
    rw [← externalCovarianceFunctional_doubled]
    simp
  rw [partialWick_eq_external, markedStepLogSeries_comp splitAlg E phiEmbed hE,
    PowerSeries.coeff_map]
  rfl

/-- A coefficient of the selected native receiving step in external
Gaussian units, before the scalar is extracted. The exponent and mark
use the actual native kinetic subtraction and field divisor. -/
theorem coeff_nativeReceiving_markedStepLogSeries (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (V : Alg (irDim (packet7InitialRadius D) L)) (r : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
    let cov := nativeReceivingCovariance D g L j
    let E := externalCovarianceFunctional (Matrix.diagonal cov)
    let Z := firstSourceExternalMomentSeries E (splitAlg X)
    let M := firstSourceExternalMomentSeries (E.comp (LinearMap.mulRight ℂ (splitAlg J))) (splitAlg X)
    coeff r (markedStepLogSeries (partialWick cov) X J) = phiEmbed (coeff r (Z.invOfUnit 1 * M)) :=
  coeff_markedStepLogSeries_partialWick _ _ _ r

end TiltedIsing.Impl.Reference.Packet7R1
