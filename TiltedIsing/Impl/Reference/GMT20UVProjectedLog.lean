-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Resummation after projection to the scale-zero exterior algebra -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters TiltedIsing.Impl.RG Filter
open scoped Topology

private theorem finiteMomentLog_map {m d : ℕ} (R : Alg m →ₐ[ℂ] Alg d)
    (C : Fin m → ℂ) (X : Alg m) (r : ℕ) :
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (R.toLinearMap.comp (partialWick C)) X) r =
      R (stepLogCoefficient C X r) := by
  rw [stepLogCoefficient, firstSourceOrdinaryLogCoefficient_map_algHom]
  congr 1
  ext n
  rw [PowerSeries.coeff_map]
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change _ = R (_ • _)
  rw [map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- One can sum the logarithmic coefficients in the target algebra of the
projection, including its vacuum coefficient. -/
theorem TwoBlock.projectedWeight_logNormalized_of_summable
    {m d : ℕ} (R : Alg m →ₐ[ℂ] Alg d) (C : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0)
    (hSum : ∀ U, Summable fun r => ‖(basis d).coord U (R (stepLogCoefficient C X r))‖) :
    let W := R (partialWick C (expTrunc X))
    let A := ∑ U, (∑' r, (basis d).coord U (R (stepLogCoefficient C X r))) • basis d U
    scalarPart W = Complex.exp (scalarPart A) ∧
      logNormalized W = A - algebraMap ℂ (Alg d) (scalarPart A) := by
  intro W A
  letI targetFinite : FiniteDimensional ℂ (Alg d) := Module.Finite.of_basis (basis d)
  letI targetRing := firstSourceFiniteAlgebraNormedRing (Alg d)
  letI targetAlgebra := firstSourceFiniteAlgebraNormedAlgebra (Alg d)
  letI targetComplete := firstSourceFiniteAlgebra_complete (Alg d)
  letI targetNormOne := firstSourceFiniteAlgebra_normOne (Alg d)
  let E := R.toLinearMap.comp (partialWick C)
  let F := firstSourceExternalMomentSeries E X
  have hF : PowerSeries.coeff 0 F = 1 := by
    simp [F, firstSourceExternalMomentSeries, E, partialWick_one]
  let a (r : ℕ) := R (stepLogCoefficient C X r)
  have hre (r : ℕ) : ∑ U, (basis d).coord U (a r) • basis d U = a r := by
    simp [Module.Basis.coord_apply]
  have hnorm : Summable (fun r => ‖a r‖) := by
    refine (summable_sum (fun U (_ : U ∈ Finset.univ) => (hSum U).mul_right ‖basis d U‖))
      |>.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro r
    rw [← hre r]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ => norm_smul_le _ _)
  have htsum : ∑' r, a r = A := by
    calc
      ∑' r, a r = ∑' r, ∑ U, (basis d).coord U (a r) • basis d U :=
        tsum_congr fun r => (hre r).symm
      _ = ∑ U, ∑' r, (basis d).coord U (a r) • basis d U :=
        Summable.tsum_finsetSum fun U _ => (hSum U).of_norm.smul_const _
      _ = A := Finset.sum_congr rfl fun U _ => (hSum U).of_norm.tsum_smul_const _
  have hcoeff (r : ℕ) : firstSourceOrdinaryLogCoefficient F r = a r :=
    finiteMomentLog_map R C X r
  have hkey := firstSourceOrdinary_exp_log_tsum_of_summable F hF
    (show Summable fun r => ‖firstSourceOrdinaryLogCoefficient F r‖ by
      simpa only [hcoeff] using hnorm)
  simp only [hcoeff, htsum] at hkey
  have hmoment : (∑' r, PowerSeries.coeff r F) = W := by
    rw [tsum_eq_sum (s := Finset.range (4 * m + 2))]
    · simp only [F, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, W, expTrunc,
        map_sum, map_smul, E, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    · intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      simp [F, firstSourceExternalMomentSeries,
        pow_eq_zero_of_scalarPart_eq_zero_of_le hX (by omega : 4 * m + 1 ≤ r)]
  rw [hmoment] at hkey
  have hexp (Y : Alg d) (hY : scalarPart Y = 0) : NormedSpace.exp Y = expTrunc Y := by
    rw [NormedSpace.exp_eq_tsum ℂ, expTrunc]
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [pow_eq_zero_of_scalarPart_eq_zero_of_le hY (by omega), smul_zero]
  let s := scalarPart A
  let B := A - algebraMap ℂ (Alg d) s
  have hB : scalarPart B = 0 := by
    rw [show B = A - algebraMap ℂ (Alg d) s from rfl, map_sub, scalarPart_algebraMap]
    exact sub_self s
  have hA : A = algebraMap ℂ (Alg d) s + B := by dsimp only [B]; abel
  have hrad (Y : Alg d) : Y ∈ Metric.eball (0 : Alg d)
      (NormedSpace.expSeries ℂ (Alg d)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hsplit : NormedSpace.exp A = Complex.exp s • expTrunc B := by
    rw [hA, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Algebra.commutes s B)
      (hrad _) (hrad _), ← NormedSpace.algebraMap_exp_comm, hexp B hB, Complex.exp_eq_exp_ℂ,
      Algebra.smul_def]
  rw [hsplit] at hkey
  refine ⟨?_, ?_⟩
  · rw [← hkey, map_smul, scalarPart_expTrunc_of_scalarPart_eq_zero hB, smul_eq_mul, mul_one]
  · rw [← hkey, logNormalized_smul (Complex.exp_ne_zero s), logNormalized_expTrunc hB]

private theorem nativeExponent_scalar_zero (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    scalarPart (substitute (gmt20NativeUVVertex P χ v g L N)) = 0 := by
  have h (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if χ.cutoff P L N n = 0 then (0 : Alg (irDim (gmt20NativeUVRadius N) L))
        else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    split_ifs <;> simp [scalarPart_phiMode]
  simp only [scalarPart_substitute, gmt20NativeUVVertex, map_smul, map_sum, scalarPart_mul, h,
    mul_zero, smul_zero, Finset.sum_const_zero]

/-- Absolute summability on the radius-`c` carrier suffices for the
native finite vacuum guard and the coefficient identity of its logarithm. -/
theorem gmt20NativeUVLog_eq_projectedSeries_of_summable
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let C := gmt20NativeUVCovariance P χ c L N
    let X := substitute (gmt20NativeUVVertex P χ v g L N)
    let R := gmt20NativeRestrictModes b c L
    let W := gmt20NativeUVWeight P χ c v g L N
    (∀ U, Summable fun r => ‖(basis _).coord U (R (stepLogCoefficient C X r))‖) →
    scalarPart W ≠ 0 ∧ ∀ U : Finset (Fin (4 * irDim c L)), U.Nonempty →
      (basis _).coord U (logNormalized W) =
        ∑' r, (basis _).coord U (R (stepLogCoefficient C X r)) := by
  intro b C X R W hSum
  obtain ⟨hW, hlog⟩ := TwoBlock.projectedWeight_logNormalized_of_summable R C
    (nativeExponent_scalar_zero P χ v g L N) hSum
  change scalarPart W = _ at hW
  change logNormalized W = _ at hlog
  refine ⟨hW.trans_ne (Complex.exp_ne_zero _), ?_⟩
  intro U hU
  rw [hlog, map_sub, coord_algebraMap_of_nonempty hU, sub_zero, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem coord_sum_scaled_basis {m : ℕ}
    (a : Finset (Fin (4*m)) → ℂ) (U : Finset (Fin (4*m))) :
    (basis m).coord U (∑ V, a V • basis m V) = a U := by
  classical
  rw [map_sum]
  simp only [map_smul, coord_basis, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- At a fixed period, a summable majorant on the retained logarithmic
coefficients and convergence at every order on nonempty words identify
the coefficients of the actual UV restart. The vacuum only needs the
majorant, since normalization sets its limit to zero. -/
theorem gmt20NativeUVRestart_tendsto_coord_of_projectedSeries
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) :
    let m := irDim c L
    let W := gmt20NativeUVWeight P χ c v g L
    let A (N : ℤ) (U : Finset (Fin (4*m))) (r : ℕ) :=
      (basis m).coord U (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (stepLogCoefficient (gmt20NativeUVCovariance P χ c L N)
          (substitute (gmt20NativeUVVertex P χ v g L N)) r))
    (∀ U, ∃ B : ℕ → ℝ, Summable B ∧ ∀ᶠ N in atTop, ∀ r, ‖A N U r‖ ≤ B r) →
    (∀ U : Finset (Fin (4*m)), U.Nonempty → ∀ r, ∃ a : ℂ,
      Tendsto (fun N => A N U r) atTop (𝓝 a)) →
    ∀ U, Tendsto (fun N => (basis m).coord U (logNormalized (W N))) atTop
      (𝓝 ((basis m).coord U (gmt20NativeUVRestart P χ c v g L))) := by
  intro m W A hBound hOrder U
  have hSum (V : Finset (Fin (4*m))) : ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N V r‖ := by
    obtain ⟨B, hB, h⟩ := hBound V
    exact h.mono fun N hN => hB.of_nonneg_of_le (fun r => norm_nonneg _) hN
  have hlog : ∀ᶠ N : ℤ in atTop, scalarPart (W N) ≠ 0 ∧
      ∀ V : Finset (Fin (4*m)), V.Nonempty →
        (basis m).coord V (logNormalized (W N)) = ∑' r, A N V r := by
    filter_upwards [Filter.eventually_all.mpr hSum] with N hN
    exact gmt20NativeUVLog_eq_projectedSeries_of_summable P χ c v g L N hN
  have hLimit : ∃ z : ℂ,
      Tendsto (fun N => (basis m).coord U (logNormalized (W N))) atTop (𝓝 z) := by
    by_cases hU : U.Nonempty
    · choose a ha using hOrder U hU
      obtain ⟨B, hB, h⟩ := hBound U
      refine ⟨∑' r, a r, (tendsto_tsum_of_dominated_convergence hB ha h).congr' ?_⟩
      exact hlog.mono fun N hN => (hN.2 U hU).symm
    · have hU' : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      subst U
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hlog] with N hN
      exact (scalarPart_logNormalized hN.1).symm
  obtain ⟨z, hz⟩ := hLimit
  have hrestart : (basis m).coord U (gmt20NativeUVRestart P χ c v g L) = z := by
    let a (V : Finset (Fin (4*m))) : ℂ :=
      limUnder atTop fun N : ℤ => (basis m).repr (logNormalized (W N)) V
    have hcoord := coord_sum_scaled_basis a U
    change (basis m).coord U (gmt20NativeUVRestart P χ c v g L) = a U at hcoord
    have hz' : Tendsto (fun N => (basis m).repr (logNormalized (W N)) U) atTop (𝓝 z) := hz
    exact hcoord.trans hz'.limUnder_eq
  rw [hrestart]
  exact hz

end TiltedIsing.Impl.Reference

