-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import Mathlib.Tactic

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open GMT20Parameters
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

theorem packet8UV_unlogged_vacuum_readout (D : AdaptedInfraredCutoffData)
    (u : ℂ) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian u J L N 0) =
      ∑ k ∈ Finset.range (4 * irDim (gmt20NativeUVRadius N) L + 2),
        ((k.factorial : ℂ)⁻¹) * u ^ k *
          gaussianCovarianceFunctional
            (Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters D)
              packet7C3UVProfile (packet7InitialRadius D) L N))
            ((gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L)
              (gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile
                packet7Gaussian 1 L N)) ^ k) := by
  classical
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let b := gmt20NativeUVRadius N
  let m := irDim b L
  let H := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  have hVertex : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N =
      u • H := by
    simp [H, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul, mul_assoc]
  have hSource : gmt20SignedUVSourceTerm P packet7C3UVProfile L N J 0 = 0 := by
    simp [gmt20SignedUVSourceTerm]
  change scalarPart (gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
      (expTrunc (substitute
        (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N J 0))))) = _
  rw [hSource, add_zero, hVertex, map_smul, scalarPart_restrictModes]
  simp only [expTrunc, map_sum, map_smul, smul_pow, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [partialWick_vacuum_moment]
  simp only [P, c, b, H]
  ring

theorem packet8UV_unlogged_weight_moment_series (D : AdaptedInfraredCutoffData)
    (u : ℂ) (L : ℝ) (N : ℤ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ)
    (t : Fin 2 → ℂ) :
    scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian u J L N t) =
      ∑ k ∈ Finset.range (4 * irDim (gmt20NativeUVRadius N) L + 2),
        ((k.factorial : ℂ)⁻¹) *
          gaussianCovarianceFunctional
            (Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters D)
              packet7C3UVProfile (packet7InitialRadius D) L N))
            ((gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L)
              (gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile
                packet7Gaussian u L N +
                gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile
                  L N J t)) ^ k) := by
  classical
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let b := gmt20NativeUVRadius N
  change scalarPart (gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
      (expTrunc (substitute
        (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t))))) = _
  rw [scalarPart_restrictModes]
  simp only [expTrunc, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [partialWick_vacuum_moment]

end TiltedIsing.Impl.RG.Weak51

end
