-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.RG.WardSignedSource
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.RG.WardMixedDerivative
import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import all TiltedIsing.Impl.Reference.C3WardLabelledLog
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog

/-! # Mixed UV logarithms on the two labelled Ward profiles -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters
open scoped SchwartzMap

/-- At finite UV cutoff the signed run and the marked Ward integration have the
same mixed scalar, under the ordinary vacuum guard. -/
theorem packet8WardUV_mixedDerivative_eq_of_nonzeroVacuum
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (N : ℤ)
    (a b : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
    let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
    let W := packet7C3WardUVWeight D (g : ℂ) L N
      (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
    scalarPart W.ordinary ≠ 0 →
      gmt20MixedDerivative (packet8UVScalarN D (g : ℂ)
        (packet9BareProfileFourier J (packet9InitialDensity D g)) L N) =
        scalarPart W.mixedLog := by
  intro J f₁ f₂ W hW
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let R := gmt20NativeUVRadius N
  let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N
  let X := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign a) f₁
  let Y := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b) f₂
  let F := (gmt20NativeRestrictModes R c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let Z (s t : ℂ) := scalarPart (F (expTrunc (substitute A) *
    expTrunc (s • substitute X + t • substitute Y)))
  let K := packet9BareProfileFourier J (packet9InitialDensity D g)
  have hweight (s t : ℂ) :
      scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) K L N ![s, t]) = Z s t := by
    have hinsert : gmt20SignedUVSourceTerm P packet7C3UVProfile L N K ![s, t] =
        s • X + t • Y := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
        packet8WardSignedUVSourceTerm_eq D g L hL N a b J₁ J₂ ![s, t]
    have hX := testedDensity_commute D (g : ℂ) L N (packet8ChiralitySign a) f₁ A
    have hY := testedDensity_commute D (g : ℂ) L N (packet8ChiralitySign b) f₂ A
    have hcomm : Commute (substitute A) (s • substitute X + t • substitute Y) :=
      (((hX.symm.map substitute).smul_right s).add_right
        ((hY.symm.map substitute).smul_right t))
    have hzero : scalarPart (s • substitute X + t • substitute Y) = 0 := by
      rw [map_add, map_smul, map_smul, scalarPart_substitute, scalarPart_substitute,
        testedDensity_scalar, testedDensity_scalar, smul_zero, smul_zero, add_zero]
    unfold gmt20SignedUVWeight
    rw [hinsert, map_add, map_add, map_smul, map_smul, expTrunc_add_of_commute hcomm
      (scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian (g : ℂ) L N) hzero]
    rfl
  have hvec : (![0, 0] : Fin 2 → ℂ) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hzero := hweight 0 0
  rw [hvec] at hzero
  have hvac : scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
      (g : ℂ) K L N 0) ≠ 0 := by
    rw [gmt20SignedUVWeight_zero]
    exact hW
  have hdiff : ContDiffAt ℂ 2 (packet8UVScalarN D (g : ℂ) K L N) 0 :=
    (FiniteWindow.gmt20SignedUVLogRatio_analyticAt_of_nonzeroVacuum
      P packet7C3UVProfile c packet7Gaussian (g : ℂ) K L N hvac).contDiffAt
  have hlog (s t : ℂ) : packet8UVScalarN D (g : ℂ) K L N ![s, t] =
      Complex.log (Z s t / Z 0 0) := by
    unfold packet8UVScalarN
    rw [hweight, hzero]
  rw [packet8WardMixedDerivative_eq_of_contDiffAt hdiff]
  simp only [hlog]
  exact (packet7C3WardUVWeight_mixedLog_eq_basedLog_deriv D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂ hW).symm

end TiltedIsing.Impl.RG.Weak51
