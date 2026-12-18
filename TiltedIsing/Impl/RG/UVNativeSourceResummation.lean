-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout

/-! # Resummation of the sourced physical logarithm after retention -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Absolute summability of the connected orders after retaining the
slow field modes gives the finite sourced vacuum and every positive-field
coordinate of the actual normalized UV logarithm. -/
theorem packet9UV_signedWeight_hasSum_of_projectedOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ) :
    let P := packet7C3Parameters D
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let R := gmt20NativeRestrictModes b c L
    let X := substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N +
      gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t)
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let W := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t
    let a (U : Finset (Fin (4 * irDim c L))) (k : ℕ) :=
      (basis _).coord U (R (stepLogCoefficient C X k))
    (∀ U, Summable fun k => ‖a U k‖) →
      scalarPart W = Complex.exp (∑' k, a ∅ k) ∧
        ∀ U, U.Nonempty → HasSum (a U) ((basis _).coord U (logNormalized W)) := by
  classical
  intro P b c R X C W a hs
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then 0 else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    split_ifs <;> simp [scalarPart_phiMode]
  have hv := scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian g L N
  have hj (i : Fin m) : scalarPart (gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)) = 0 := by
    simp only [gmt20NativeProfileInsertion, map_smul, map_sum, scalarPart_mul, hfield,
      mul_zero, smul_zero, Finset.sum_const_zero]
  have hX : scalarPart X = 0 := by
    simp only [X, map_add, hv, zero_add, scalarPart_substitute, gmt20SignedUVSourceTerm,
      map_sum, map_smul, hj, smul_zero, Finset.sum_const_zero]
  obtain ⟨hW, hLog⟩ := TwoBlock.projectedWeight_logNormalized_of_summable R C hX hs
  have hcoord (U : Finset (Fin (4 * irDim c L))) :
      (basis _).coord U (∑ V, (∑' k, a V k) • basis _ V) = ∑' k, a U k := by
    simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change scalarPart W = _ at hW
  change logNormalized W = _ at hLog
  exact ⟨by rwa [show scalarPart = (basis _).coord ∅ from rfl, hcoord] at hW,
    fun U hU => by
      rw [hLog, map_sub, coord_algebraMap_of_nonempty hU, sub_zero, hcoord]
      exact (hs U).of_norm.hasSum⟩

end TiltedIsing.Impl.RG.Weak51
