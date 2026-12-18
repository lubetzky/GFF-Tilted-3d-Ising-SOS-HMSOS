-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic

/-! # The coupling-derivative identity in logarithmic form

For a unit partition series the first logarithmic derivatives can be
computed as (Z^{-1}partial_i Z). Differentiating once more gives
the connected mixed derivative plus the product term.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open MvPowerSeries

/-- The logarithmic derivative of a unit formal generating series in
the indicated coupling or source direction. -/
@[expose] noncomputable def referenceUV_logDerivative {σ R : Type*} [CommRing R]
    (Z : (MvPowerSeries σ R)ˣ) (i : σ) : MvPowerSeries σ R :=
  (↑Z⁻¹ : MvPowerSeries σ R) * pderiv i Z

/-- The product term in the coupling-derivative identity comes from the exact relation between
mixed partition derivatives and mixed logarithmic derivatives. -/
theorem referenceUV_mixed_logDerivative {σ R : Type*} [CommRing R]
    (Z : (MvPowerSeries σ R)ˣ) (i j : σ) :
    (↑Z⁻¹ : MvPowerSeries σ R) * pderiv i (pderiv j Z) =
      pderiv i (referenceUV_logDerivative Z j) +
      referenceUV_logDerivative Z i * referenceUV_logDerivative Z j := by
  rw [referenceUV_logDerivative, (pderiv i).leibniz, pderiv_inv]
  simp only [referenceUV_logDerivative, smul_eq_mul]
  ring

/-- The chain-rule step of the coupling-derivative identity, written in logarithmic derivatives.
Here `v` assigns the constant multiplier to each paired source mode.
The input is the linear partition-series identity before taking logs. -/
theorem referenceUV_couplingLog_of_partition_derivative {σ R ι : Type*} [CommRing R]
    (Z : (MvPowerSeries σ R)ˣ) (g : σ) (S : Finset ι)
    (plus minus : ι → σ) (v : ι → R)
    (hZ : pderiv g Z =
      ∑ p ∈ S, v p • pderiv (plus p) (pderiv (minus p) (Z : MvPowerSeries σ R))) :
    referenceUV_logDerivative Z g =
      ∑ p ∈ S, v p •
        (pderiv (plus p) (referenceUV_logDerivative Z (minus p)) +
          referenceUV_logDerivative Z (plus p) * referenceUV_logDerivative Z (minus p)) := by
  calc
    _ = ∑ p ∈ S, v p •
        ((↑Z⁻¹ : MvPowerSeries σ R) * pderiv (plus p) (pderiv (minus p) (Z : MvPowerSeries σ R))) := by
      rw [referenceUV_logDerivative, hZ, Finset.mul_sum]
      simp only [mul_smul_comm]
    _ = _ := by simp only [referenceUV_mixed_logDerivative]

end TiltedIsing.Impl.RG
