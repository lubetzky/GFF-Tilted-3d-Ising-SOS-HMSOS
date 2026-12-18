-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareScalarQuotient
import all TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import Mathlib.Tactic

/-! # Full marked logarithmic resummation on the finite grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian quotient of the marked endpoint is the sum of its
full singleton-marked logarithmic coefficients. This reads the retained
polynomial as well as the scalar in the same shell (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellQuotient_eq_tsum_gridLog_of_summable
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V Q : Algebra d)
    (hV : GrassmannEven V) (hVQ : Commute V Q) :
    let shell := finiteVolumeShellMoment C LinearMap.id P
    let log r := finiteVolumeBBFGridLogCoefficient C P V r
    let mark r := deriv (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (r + 1)) 0
    IsUnit (shell (NormedSpace.exp V)) →
    Summable (fun r => ‖log r‖) →
    Summable (fun r => ‖mark r‖) →
    Ring.inverse (shell (NormedSpace.exp V)) * shell (NormedSpace.exp V * Q) =
      ∑' r, mark r := by
  intro shell log mark hunit hlog hmark
  let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
  let E := ((externalCovarianceFunctional (d := d) C).comp F.toLinearMap).toContinuousLinearMap
  let f (t : ℂ) := firstSourceExternalMomentSeries E.toLinearMap (V + t • Q)
  have hE : E 1 = 1 := by
    change externalCovarianceFunctional C (F 1) = 1
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  have hzero (t : ℂ) : PowerSeries.coeff 0 (f t) = 1 := by
    simp [f, firstSourceExternalMomentSeries, hE]
  let L : ℕ → Algebra d := fun n => ((n.factorial : ℂ)⁻¹) • V ^ n
  let B : ℕ → Algebra d
    | 0 => 0
    | n + 1 => E (L n * Q)
  have hnorm : Summable (fun n => ‖L n‖) :=
    NormedSpace.norm_expSeries_summable_of_mem_ball' (𝕂 := ℂ) V
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top V 0)
  have hsum : HasSum L (NormedSpace.exp V) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) V
  have hmass (J : Algebra d →L[ℂ] Algebra d) : Summable (fun n => ‖J (L n)‖) :=
    (hnorm.mul_left ‖J‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => J.le_opNorm (L n))
  let M : Algebra d →L[ℂ] Algebra d := E.comp ((LinearMap.mulRight ℂ Q).toContinuousLinearMap)
  have hf (n : ℕ) : PowerSeries.coeff n (f 0) = E (L n) := by
    simp [f, firstSourceExternalMomentSeries, L]
  have hB (n : ℕ) : B (n + 1) = M (L n) := rfl
  have hderiv (n : ℕ) : HasDerivAt (fun t => PowerSeries.coeff n (f t)) (B n) 0 := by
    cases n with
    | zero =>
      simp_rw [hzero]
      exact hasDerivAt_const _ _
    | succ n =>
      have hbase : HasDerivAt (fun t : ℂ => V + t • Q) Q 0 := by
        simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const Q).const_add V)
      have hp := hbase.fun_pow' (n + 1)
      simp only [zero_smul, add_zero, Nat.pred_succ] at hp
      have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
          V ^ (n - i) * Q * V ^ i = V ^ n * Q := by
        rw [mul_assoc, ← (hVQ.pow_left i).eq, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ] at hp
      have hd := (E.hasFDerivAt.comp_hasDerivAt 0 hp).fun_const_smul (((n + 1).factorial : ℂ)⁻¹)
      convert hd using 1
      · funext t
        simp only [f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
          ContinuousLinearMap.coe_coe]
        rfl
      · change E (((n.factorial : ℂ)⁻¹) • V ^ n * Q) =
          (((n + 1).factorial : ℂ)⁻¹) • E ((↑(n + 1) : ℂ) • (V ^ n * Q))
        rw [smul_mul_assoc, map_smul, map_smul, smul_smul, Nat.factorial_succ,
          Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀, mul_one]
        exact_mod_cast Nat.succ_ne_zero n
  let k (n : ℕ) := deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0
  have hk (r : ℕ) : k (r + 1) = mark r := rfl
  have hk0 : k 0 = 0 := by simp [k, firstSourceOrdinaryLogCoefficient]
  have hmarked : Summable (fun n => ‖k n‖) :=
    (summable_nat_add_iff 1).mp (by simpa only [hk] using hmark)
  have hlog' (r : ℕ) : firstSourceOrdinaryLogCoefficient (f 0) r = log r := by
    simp only [f, zero_smul, add_zero]
    rfl
  let π := parityMap (GeneratorSpace d)
  have hf_even : (f 0).map π.toRingHom = f 0 := by
    ext n
    simp only [PowerSeries.coeff_map, hf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change π (externalCovarianceFunctional C (F (L n))) = _
    rw [← externalCovarianceFunctional_parityMap, parityMap_exteriorMap]
    have hL : parityMap (GeneratorSpace d) (L n) = L n := by
      simp only [L, map_smul, map_pow, (grassmannEven_iff_parityMap _).mp hV]
    rw [hL]
    rfl
  have hlog_even (r : ℕ) : π (log r) = log r := by
    rw [← hlog', referenceLatticeUV_firstSourceOrdinaryLogCoefficient_map_algHom, hf_even]
  have hsum_even : GrassmannEven (∑' r, log r) := by
    rw [grassmannEven_iff_parityMap]
    let πc := π.toLinearMap.toContinuousLinearMap
    change πc (∑' r, log r) = _
    rw [πc.map_tsum hlog.of_norm]
    exact tsum_congr hlog_even
  have hcomm : Commute (∑' r, firstSourceOrdinaryLogCoefficient (f 0) r) (∑' r, k r) := by
    simp_rw [hlog']
    exact hsum_even.commute _
  have hsumLog := witnessEndpoint_log_deriv_mul_moment_of_summable f B hzero hderiv
    (by simpa only [hf] using hmass E)
    ((summable_nat_add_iff 1).mp (by simpa only [hB] using hmass M))
    (by simpa only [hlog'] using hlog) hmarked hcomm
  have hmoment : (∑' n, PowerSeries.coeff n (f 0)) = shell (NormedSpace.exp V) := by
    simp_rw [hf]
    exact (hsum.map E E.continuous).tsum_eq
  have hins : (∑' n, B n) = shell (NormedSpace.exp V * Q) := by
    have hBs : Summable B :=
      (summable_nat_add_iff 1).mp (by simpa only [hB] using (hmass M).of_norm)
    rw [← hBs.sum_add_tsum_nat_add 1, Finset.sum_range_one, show B 0 = 0 from rfl, zero_add]
    simp_rw [hB]
    exact (hsum.map M M.continuous).tsum_eq
  rw [hmoment, hins] at hsumLog
  rw [hsumLog, ← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul,
    ← hmarked.of_norm.sum_add_tsum_nat_add 1, Finset.sum_range_one, hk0, zero_add]
  exact tsum_congr hk

end TiltedIsing.Impl.Transfer
