-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import TiltedIsing.Impl.RG.FiniteCutoffModeRestriction

import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import Mathlib.Tactic

/-! # Exponentiation of the finite reference vacuum series -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- Only the scalar connected orders are needed to exponentiate the
actual finite signed vacuum with any number of independently tested
source slots. Restriction to the retained carrier preserves this scalar. -/
theorem packet9UV_signedVacuum_eq_exp_of_scalarOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ) :
    let P := packet7C3Parameters D
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
    let X := substitute (V + gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t)
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let a n := (basis _).coord ∅ (gmt20NativeRestrictModes b c L (stepLogCoefficient C X n))
    Summable (fun n => ‖a n‖) →
    scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t) =
      Complex.exp (∑' n, a n) := by
  intro P b c V X C a hSum
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then
        0 else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    split_ifs <;> simp [scalarPart_phiMode]
  have hV : scalarPart (substitute V) = 0 :=
    scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian g L N
  have hJ (i : Fin m) : scalarPart (gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)) = 0 := by
    simp only [gmt20NativeProfileInsertion, map_smul, map_sum, scalarPart_mul, hfield,
      mul_zero, smul_zero, Finset.sum_const_zero]
  have hX : scalarPart X = 0 := by
    simp only [X, map_add, hV, zero_add, scalarPart_substitute, gmt20SignedUVSourceTerm,
      map_sum, map_smul, hJ, smul_zero, Finset.sum_const_zero]
  have hRead n :
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) X) n = a n := by
    change _ = scalarPart (gmt20NativeRestrictModes b c L (stepLogCoefficient C X n))
    rw [scalarPart_restrictModes, vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
      scalarPart_phiEmbed, map_smul, smul_eq_mul]
  rw [gmt20SignedUVWeight_scalarPart_eq_partialWick]
  exact (scalarPart_partialWick_expTrunc_eq_exp_of_summable C hX
    (hSum.congr (fun n => congrArg norm (hRead n).symm))).trans
      (congrArg Complex.exp (tsum_congr hRead))

end TiltedIsing.Impl.RG.Weak51
end
