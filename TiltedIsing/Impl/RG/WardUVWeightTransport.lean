-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSignedSource
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import all TiltedIsing.Impl.Reference.C3WardLabelledLog
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog

/-! # Signed UV weight in the two tested Ward fields -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The finite signed UV weight uses exactly the two tested Ward insertions
on the retained algebra. This equality preserves the exterior coordinates
needed for the marked restart as well as the scalar coordinate. -/
theorem packet8WardSignedUVWeight_eq (D : AdaptedInfraredCutoffData)
    (g L : ℝ) (hL : 0 < L) (N : ℤ)
    (a b : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (t : Fin 2 → ℂ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let X := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign a)
      (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
    let Y := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b)
      (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))
    gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian (g : ℂ)
        (packet9BareProfileFourier J (packet9InitialDensity D g)) L N t =
      gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
          (expTrunc (substitute
            (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N)) *
            expTrunc (t 0 • substitute X + t 1 • substitute Y))) := by
  intro P c J X Y
  let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N
  have hX : Commute X A := testedDensity_commute D _ L N (packet8ChiralitySign a) _ A
  have hY : Commute Y A := testedDensity_commute D _ L N (packet8ChiralitySign b) _ A
  have hcomm : Commute (substitute A) (t 0 • substitute X + t 1 • substitute Y) :=
    (((hX.symm.map substitute).smul_right (t 0)).add_right
      ((hY.symm.map substitute).smul_right (t 1)))
  have hzero : scalarPart (t 0 • substitute X + t 1 • substitute Y) = 0 := by
    rw [map_add, map_smul, map_smul, scalarPart_substitute, scalarPart_substitute,
      testedDensity_scalar, testedDensity_scalar, smul_zero, smul_zero, add_zero]
  have hinsert :
      gmt20SignedUVSourceTerm P packet7C3UVProfile L N
        (packet9BareProfileFourier J (packet9InitialDensity D g)) t = t 0 • X + t 1 • Y :=
    packet8WardSignedUVSourceTerm_eq D g L hL N a b J₁ J₂ t
  unfold gmt20SignedUVWeight
  rw [hinsert, map_add, map_add, map_smul, map_smul, expTrunc_add_of_commute hcomm
    (scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian (g : ℂ) L N) hzero]

private theorem wardWeight_readout_derivatives {m : ℕ} (E : Alg m →ₗ[ℂ] ℂ)
    (U X Y : Alg m) (hX : scalarPart X = 0) (hY : scalarPart Y = 0)
    (hXY : Commute X Y) :
    let Z (s t : ℂ) := E (U * expTrunc (s • X + t • Y))
    deriv (fun s => Z s 0) 0 = E (U * X) ∧
      deriv (Z 0) 0 = E (U * Y) ∧
      deriv (fun t => deriv (fun s => Z s t) 0) 0 = E (U * X * Y) := by
  intro Z
  have hleft (t : ℂ) : HasDerivAt (fun s => Z s t)
      (E (U * X * expTrunc (t • Y))) 0 := by
    have h := readout_expTrunc_smul_hasDerivAt
      ((E.comp (LinearMap.mulLeft ℂ U)).comp
        (LinearMap.mulRight ℂ (expTrunc (t • Y)))) X hX
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← mul_assoc] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change E (U * expTrunc (s • X + t • Y)) =
      E (U * expTrunc (s • X) * expTrunc (t • Y))
    rw [expTrunc_add_of_commute ((hXY.smul_left s).smul_right t)
      (by rw [map_smul, hX, smul_zero]) (by rw [map_smul, hY, smul_zero]), mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_smul, expTrunc_zero, mul_one] using (hleft 0).deriv
  · have h := readout_expTrunc_smul_hasDerivAt (E.comp (LinearMap.mulLeft ℂ U)) Y hY
    simpa only [Z, zero_smul, zero_add, LinearMap.comp_apply, LinearMap.mulLeft_apply] using h.deriv
  · simp only [funext fun t => (hleft t).deriv]
    exact (readout_expTrunc_smul_hasDerivAt (E.comp (LinearMap.mulLeft ℂ (U * X))) Y hY).deriv

/-- Every linear exterior readout of the signed finite UV weight has the
two singleton derivatives and the mixed derivative specified by the Ward
weight on that same cutoff. -/
theorem packet8WardSignedUVWeight_derivatives (D : AdaptedInfraredCutoffData)
    (g L : ℝ) (hL : 0 < L) (N : ℤ)
    (a b : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (E : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
    let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
    let W := packet7C3WardUVWeight D (g : ℂ) L N
      (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
    let Z (s t : ℂ) := E (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ)
      (packet9BareProfileFourier J (packet9InitialDensity D g)) L N ![s, t])
    deriv (fun s => Z s 0) 0 = E W.left ∧ deriv (Z 0) 0 = E W.right ∧
      deriv (fun t => deriv (fun s => Z s t) 0) 0 = E W.mixed := by
  intro J f₁ f₂ W Z
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let F := (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian
    (g : ℂ) L N))
  let X := substitute (packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign a) f₁)
  let Y := substitute (packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b) f₂)
  have hZ : Z = fun s t => (E.comp F) (U * expTrunc (s • X + t • Y)) := by
    funext s t
    simpa only [J, P, c, F, U, X, Y, f₁, f₂, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Z] using
      congrArg E (packet8WardSignedUVWeight_eq D g L hL N a b J₁ J₂ ![s, t])
  rw [hZ]
  exact wardWeight_readout_derivatives (E.comp F) U X Y
    ((scalarPart_substitute _).trans (testedDensity_scalar D _ L N _ _))
    ((scalarPart_substitute _).trans (testedDensity_scalar D _ L N _ _))
    ((testedDensity_commute D (g : ℂ) L N (packet8ChiralitySign a) f₁ _).map substitute)

end TiltedIsing.Impl.RG.Weak51
