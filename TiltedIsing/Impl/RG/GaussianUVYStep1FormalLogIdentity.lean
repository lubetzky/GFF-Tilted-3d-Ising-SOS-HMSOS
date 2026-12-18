-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
public import TiltedIsing.Impl.RG.ReferenceUVCouplingLog
public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.RG.SignedReferenceShells
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG

open MvPowerSeries
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped BigOperators

/-- The finite Gaussian moment readout for the unlogged UV weight with
the source insertions in `S` marked before taking the coupling coefficient.
The finite product is written in increasing source-label order. -/
noncomputable def packet8UVMarkedMomentReadout (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (S : Finset (Fin 2)) (u : ℂ) : ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let d := irDim (gmt20NativeUVRadius N) L
  let B := gmt20NativeUVBareColourMap d
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let marked := ((S.sort (fun i j : Fin 2 => i ≤ j)).map (fun i => B (H i))).prod
  ∑ k ∈ Finset.range (4 * d + 1),
    ((k.factorial : ℂ)⁻¹) * u ^ k *
      gaussianCovarianceFunctional C ((B V) ^ k * marked)

/-- The four unlogged source readouts required by lemma 2, packaged
as one named input for the analytic/formal logarithm step. -/
noncomputable def Packet8UVFourMarkedReadouts (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) : Prop :=
  ∀ u : ℂ,
    let W := fun t : Fin 2 → ℂ =>
      scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian u J L N t)
    W 0 = packet8UVMarkedMomentReadout D L N J ∅ u ∧
    iteratedFDeriv ℂ 1 W 0 (fun _ : Fin 1 => Pi.single 0 (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J {0} u ∧
    iteratedFDeriv ℂ 1 W 0 (fun _ : Fin 1 => Pi.single 1 (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J {1} u ∧
    gmt20MixedDerivative W = packet8UVMarkedMomentReadout D L N J {0, 1} u

/-- The mixed formal logarithmic derivative obeys the two-mark product
identity. This is the formal-series part of the analytic/formal bridge
used for the coefficient. -/
theorem referenceUV_two_mark_formalLog_product_identity
    {V A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z : (MvPowerSeries V A)ˣ)
    (hZ : (Z : MvPowerSeries V A).constantCoeff = 1) (i j : V) :
    (Z : MvPowerSeries V A) ^ 2 *
        pderiv i (pderiv j (referenceUV_formalSourceLog (Z : MvPowerSeries V A))) =
      (Z : MvPowerSeries V A) * pderiv i (pderiv j (Z : MvPowerSeries V A)) -
        pderiv i (Z : MvPowerSeries V A) * pderiv j (Z : MvPowerSeries V A) := by
  let z : MvPowerSeries V A := Z
  let zi : MvPowerSeries V A := ↑(Z⁻¹ : (MvPowerSeries V A)ˣ)
  let a := pderiv i z
  let b := pderiv j z
  let c := pderiv i (pderiv j z)
  let q := pderiv i (pderiv j (referenceUV_formalSourceLog z))
  have hlogj : pderiv j (referenceUV_formalSourceLog z) =
      referenceUV_logDerivative Z j := by
    exact referenceUV_pderiv_formalSourceLog Z hZ j
  have hlogij : q = pderiv i (referenceUV_logDerivative Z j) := by
    exact congrArg (pderiv i) hlogj
  have hmix := referenceUV_mixed_logDerivative Z i j
  rw [← hlogij] at hmix
  have hquot : zi * c = q + (zi * a) * (zi * b) := by
    simpa [z, zi, a, b, c, q, referenceUV_logDerivative] using hmix
  have hzi : z * zi = 1 := by
    change (Z : MvPowerSeries V A) * ↑(Z⁻¹ : (MvPowerSeries V A)ˣ) = 1
    exact Z.val_inv
  have hz2zi : z ^ 2 * zi = z := by
    rw [pow_two, mul_assoc, hzi, mul_one]
  have hz2zi2 : z ^ 2 * zi ^ 2 = 1 := by
    calc
      z ^ 2 * zi ^ 2 = (z * zi) * (z * zi) := by ring
      _ = 1 := by simp [hzi]
  have hleft : z ^ 2 * (zi * c) = z * c := by
    rw [← mul_assoc, hz2zi]
  have hright : z ^ 2 * ((zi * a) * (zi * b)) = a * b := by
    calc
      z ^ 2 * ((zi * a) * (zi * b)) = (z ^ 2 * zi ^ 2) * (a * b) := by ring
      _ = a * b := by rw [hz2zi2, one_mul]
  have hq : q = zi * c - (zi * a) * (zi * b) := by
    linear_combination -hquot
  change z ^ 2 * q = z * c - a * b
  rw [hq, mul_sub, hleft, hright]

end TiltedIsing.Impl.RG

end
