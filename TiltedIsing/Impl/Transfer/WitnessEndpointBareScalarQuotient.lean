-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedOrder
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import Mathlib.Analysis.Normed.Algebra.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Scalar resummation to first order in a distinguished endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

private theorem firstOrderSeries_pow {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f : ℂ → PowerSeries B)
    (g : PowerSeries (DualNumber B))
    (h : ∀ n, (PowerSeries.coeff n g).fst = PowerSeries.coeff n (f 0) ∧
      HasDerivAt (fun t => PowerSeries.coeff n (f t)) (PowerSeries.coeff n g).snd 0)
    (r : ℕ) : ∀ n, (PowerSeries.coeff n (g ^ r)).fst = PowerSeries.coeff n (f 0 ^ r) ∧
      HasDerivAt (fun t => PowerSeries.coeff n (f t ^ r)) (PowerSeries.coeff n (g ^ r)).snd 0 := by
  induction r with
  | zero =>
    intro n
    simp only [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> exact ⟨by simp, by simpa using hasDerivAt_const (0 : ℂ) _⟩
  | succ r ih =>
    intro n
    simp only [pow_succ, PowerSeries.coeff_mul, TrivSqZeroExt.fst_sum,
      TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
    simp only [(ih _).1, (h _).1]
    refine ⟨trivial, ?_⟩
    apply HasDerivAt.fun_sum
    intro ij _
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [add_comm]
    exact (ih ij.1).2.fun_mul (h ij.2).2

private theorem firstOrderSeries_log {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f : ℂ → PowerSeries B)
    (g : PowerSeries (DualNumber B))
    (h : ∀ n, (PowerSeries.coeff n g).fst = PowerSeries.coeff n (f 0) ∧
      HasDerivAt (fun t => PowerSeries.coeff n (f t)) (PowerSeries.coeff n g).snd 0)
    (n : ℕ) :
    (firstSourceOrdinaryLogCoefficient g n).fst = firstSourceOrdinaryLogCoefficient (f 0) n ∧
    HasDerivAt (fun t => firstSourceOrdinaryLogCoefficient (f t) n)
      (firstSourceOrdinaryLogCoefficient g n).snd 0 := by
  have hsub (i : ℕ) : (PowerSeries.coeff i (g - 1)).fst =
      PowerSeries.coeff i (f 0 - 1) ∧
      HasDerivAt (fun t => PowerSeries.coeff i (f t - 1))
        (PowerSeries.coeff i (g - 1)).snd 0 := by
    simp only [map_sub, PowerSeries.coeff_one]
    split_ifs with hi
    · simpa [(h i).1] using (h i).2.sub_const 1
    · simpa using h i
  unfold firstSourceOrdinaryLogCoefficient
  simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.snd_smul, (firstOrderSeries_pow (fun t => f t - 1) (g - 1) hsub _ _).1]
  exact ⟨trivial, HasDerivAt.fun_sum fun r _ =>
    (firstOrderSeries_pow (fun t => f t - 1) (g - 1) hsub r n).2.fun_const_smul _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Resummation of a moment pencil to first order when its two
summed logarithmic components commute (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_log_deriv_mul_moment_of_summable
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : ℂ → PowerSeries B) (mark : ℕ → B)
    (hzero : ∀ t, PowerSeries.coeff 0 (f t) = 1)
    (hderiv : ∀ n, HasDerivAt (fun t => PowerSeries.coeff n (f t)) (mark n) 0)
    (hf : Summable (fun n => ‖PowerSeries.coeff n (f 0)‖))
    (hm : Summable (fun n => ‖mark n‖))
    (hlog : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient (f 0) n‖))
    (hmark : Summable (fun n => ‖deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0‖))
    (hcomm : Commute (∑' n, firstSourceOrdinaryLogCoefficient (f 0) n)
      (∑' n, deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0)) :
    (∑' n, mark n) = (∑' n, PowerSeries.coeff n (f 0)) *
      ∑' n, deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0 := by
  let g : PowerSeries (DualNumber B) := PowerSeries.mk (fun n =>
    (TrivSqZeroExt.inl (PowerSeries.coeff n (f 0)) + TrivSqZeroExt.inr (mark n) : DualNumber B))
  have h (n : ℕ) : (PowerSeries.coeff n g).fst = PowerSeries.coeff n (f 0) ∧
      HasDerivAt (fun t => PowerSeries.coeff n (f t)) (PowerSeries.coeff n g).snd 0 := by
    simp only [g, PowerSeries.coeff_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add]
    exact ⟨trivial, hderiv n⟩
  have hg : PowerSeries.coeff 0 g = 1 := by
    have hconstant : HasDerivAt (fun t => PowerSeries.coeff 0 (f t)) 0 0 := by
      simp_rw [hzero]
      exact hasDerivAt_const _ _
    apply TrivSqZeroExt.ext
    · simp [g, hzero]
    · simp [g, (hderiv 0).unique hconstant]
  let k := firstSourceOrdinaryLogCoefficient g
  let u n := firstSourceOrdinaryLogCoefficient (f 0) n
  let v n := deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0
  have hfst (n : ℕ) : (k n).fst = u n := (firstOrderSeries_log f g h n).1
  have hsnd (n : ℕ) : (k n).snd = v n := (firstOrderSeries_log f g h n).2.deriv.symm
  have hk : Summable (fun n => ‖k n‖) := by
    simpa only [TrivSqZeroExt.norm_def, hfst, hsnd] using hlog.add hmark
  have hsum := firstSourceOrdinary_exp_log_tsum_of_summable g hg hk
  have hgSum : HasSum (fun n => PowerSeries.coeff n g)
      (TrivSqZeroExt.inl (∑' n, PowerSeries.coeff n (f 0)) +
        TrivSqZeroExt.inr (∑' n, mark n) : DualNumber B) := by
    have hsum := (TrivSqZeroExt.hasSum_inl _ hf.of_norm.hasSum).add
      (TrivSqZeroExt.hasSum_inr _ hm.of_norm.hasSum)
    simpa only [g, PowerSeries.coeff_mk] using hsum
  have hkSum : HasSum k (TrivSqZeroExt.inl (∑' n, u n) +
      TrivSqZeroExt.inr (∑' n, v n) : DualNumber B) := by
    have hsum := (TrivSqZeroExt.hasSum_inl _ hlog.of_norm.hasSum).add
      (TrivSqZeroExt.hasSum_inr _ hmark.of_norm.hasSum)
    have he (n : ℕ) : k n = TrivSqZeroExt.inl (u n) + TrivSqZeroExt.inr (v n) := by
      apply TrivSqZeroExt.ext
      · simp [hfst]
      · simp [hsnd]
    rw [funext he]
    exact hsum
  rw [show (∑' n, firstSourceOrdinaryLogCoefficient g n) = _ from hkSum.tsum_eq,
    hgSum.tsum_eq] at hsum
  let x : DualNumber B := TrivSqZeroExt.inl (∑' n, u n) + TrivSqZeroExt.inr (∑' n, v n)
  have hx : MulOpposite.op x.fst • x.snd = x.fst • x.snd := by
      dsimp only [x]
      simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero,
        zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        using hcomm.eq.symm
  have hExp := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) x).unique
    (TrivSqZeroExt.hasSum_expSeries_of_smul_comm ℂ x hx
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) x.fst))
  change NormedSpace.exp x = _ at hsum
  rw [hExp] at hsum
  have h0 := congrArg TrivSqZeroExt.fst hsum
  have h1 := congrArg TrivSqZeroExt.snd hsum
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
    smul_eq_mul] at h0 h1
  simpa only [x, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    using h1.symm.trans (congrArg (fun c : B => c * x.snd) h0)

set_option backward.isDefEq.respectTransparency false in
/-- Resummation of a scalar moment pencil to first order. The unmarked
and singleton-marked logarithmic coefficients are summed separately,
using the square-zero algebra for the resummation (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_scalarLog_deriv_mul_moment_of_summable
    (f : ℂ → PowerSeries ℂ) (mark : ℕ → ℂ)
    (hzero : ∀ t, PowerSeries.coeff 0 (f t) = 1)
    (hderiv : ∀ n, HasDerivAt (fun t => PowerSeries.coeff n (f t)) (mark n) 0)
    (hf : Summable (fun n => ‖PowerSeries.coeff n (f 0)‖))
    (hm : Summable (fun n => ‖mark n‖))
    (hlog : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient (f 0) n‖))
    (hmark : Summable (fun n => ‖deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0‖)) :
    (∑' n, mark n) = (∑' n, PowerSeries.coeff n (f 0)) *
      ∑' n, deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0 :=
  witnessEndpoint_log_deriv_mul_moment_of_summable f mark hzero hderiv hf hm hlog hmark
    (Commute.all _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar of the actual Gaussian quotient equals the summed
singleton-marked logarithmic vacuum coefficients. Only the scalar
unmarked and first-order series enter the resummation. -/
theorem witnessEndpoint_shellQuotient_scalar_eq_tsum_gridLog_of_summable
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V Q : Algebra d)
    (hVQ : Commute V Q) :
    let shell := finiteVolumeShellMoment C LinearMap.id P
    let scalar := grassmannScalarPart d
    IsUnit (shell (NormedSpace.exp V)) →
    Summable (fun j => ‖scalar (finiteVolumeBBFGridLogCoefficient C P V j)‖) →
    Summable (fun j => ‖scalar
      (deriv (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (j + 1)) 0)‖) →
    scalar (Ring.inverse (shell (NormedSpace.exp V)) * shell (NormedSpace.exp V * Q)) =
      ∑' j, scalar (deriv (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (j + 1)) 0) := by
  intro shell scalar hunit hlog hmark
  let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
  let E := (scalar.comp ((externalCovarianceFunctional (d := d) C).comp F.toLinearMap)).toContinuousLinearMap
  let f (t : ℂ) := firstSourceExternalMomentSeries E.toLinearMap (V + t • Q)
  have hE : E 1 = 1 := by
    change scalar (externalCovarianceFunctional C (F 1)) = 1
    rw [map_one, show scalar = grassmannScalarPart d from rfl, grassmannScalarPart_eq_augmentation]
    simp [← externalCovarianceFunctional_doubled]
  have hzero (t : ℂ) : PowerSeries.coeff 0 (f t) = 1 := by
    simp [f, firstSourceExternalMomentSeries, hE]
  let L : ℕ → Algebra d := fun n => ((n.factorial : ℂ)⁻¹) • V ^ n
  let B : ℕ → ℂ
    | 0 => 0
    | n + 1 => E (L n * Q)
  have hnorm : Summable (fun n => ‖L n‖) :=
    NormedSpace.norm_expSeries_summable_of_mem_ball' (𝕂 := ℂ) V
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top V 0)
  have hsum : HasSum L (NormedSpace.exp V) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) V
  have hmass (J : Algebra d →L[ℂ] ℂ) : Summable (fun n => ‖J (L n)‖) :=
    (hnorm.mul_left ‖J‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => J.le_opNorm (L n))
  let M : Algebra d →L[ℂ] ℂ := E.comp ((LinearMap.mulRight ℂ Q).toContinuousLinearMap)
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
  have hscalar (t : ℂ) (n : ℕ) :
      firstSourceOrdinaryLogCoefficient (f t) n =
        scalar (finiteVolumeBBFGridLogCoefficient C P (V + t • Q) n) := by
    let α : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let G := firstSourceExternalMomentSeries
      ((externalCovarianceFunctional C).comp F.toLinearMap) (V + t • Q)
    have hG : f t = G.map α.toRingHom := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map]
      simp only [f, G, firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
      let A := externalCovarianceFunctional C (F ((V + t • Q) ^ k))
      change ((k.factorial : ℂ)⁻¹) • scalar A = α (((k.factorial : ℂ)⁻¹) • A)
      rw [map_smul]
      exact congrArg (fun z : ℂ => ((k.factorial : ℂ)⁻¹) • z)
        (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation d) A)
    rw [hG, ← referenceLatticeUV_firstSourceOrdinaryLogCoefficient_map_algHom]
    exact (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation d) _).symm
  let k (n : ℕ) := deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) n) 0
  have hk (j : ℕ) : k (j + 1) = scalar
      (deriv (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (j + 1)) 0) := by
    change deriv (fun t => firstSourceOrdinaryLogCoefficient (f t) (j + 1)) 0 = _
    simp_rw [hscalar]
    exact (scalar.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (witnessEndpoint_shellGridLogOrder_hasDerivAt C P V Q j).differentiableAt.hasDerivAt).deriv
  have hk0 : k 0 = 0 := by simp [k, firstSourceOrdinaryLogCoefficient]
  have hmarked : Summable (fun n => ‖k n‖) :=
    (summable_nat_add_iff 1).mp (by simpa only [hk] using hmark)
  have hsumLog := witnessEndpoint_scalarLog_deriv_mul_moment_of_summable f B hzero hderiv
    (by simpa only [hf] using hmass E)
    ((summable_nat_add_iff 1).mp (by simpa only [hB] using hmass M))
    (by simpa only [hscalar, zero_smul, add_zero] using hlog) hmarked
  have hmoment : (∑' n, PowerSeries.coeff n (f 0)) = E (NormedSpace.exp V) := by
    simp_rw [hf]
    exact (hsum.map E E.continuous).tsum_eq
  have hins : (∑' n, B n) = E (NormedSpace.exp V * Q) := by
    have hBs : Summable B :=
      (summable_nat_add_iff 1).mp (by simpa only [hB] using (hmass M).of_norm)
    rw [← hBs.sum_add_tsum_nat_add 1, Finset.sum_range_one, show B 0 = 0 from rfl, zero_add]
    simp_rw [hB]
    exact (hsum.map M M.continuous).tsum_eq
  rw [hmoment, hins] at hsumLog
  change scalar (shell (NormedSpace.exp V * Q)) =
    scalar (shell (NormedSpace.exp V)) * ∑' n, k n at hsumLog
  let J := Ring.inverse (shell (NormedSpace.exp V)) * shell (NormedSpace.exp V * Q)
  have hmul : shell (NormedSpace.exp V) * J = shell (NormedSpace.exp V * Q) := by
    dsimp only [J]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hunit, one_mul]
  have hsne : scalar (shell (NormedSpace.exp V)) ≠ 0 := by
    rw [show scalar = grassmannScalarPart d from rfl, grassmannScalarPart_eq_augmentation]
    exact (hunit.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)).ne_zero
  have hJ : scalar J = ∑' n, k n := by
    refine mul_left_cancel₀ hsne ?_
    rw [← hsumLog, ← hmul, show scalar = grassmannScalarPart d from rfl,
      grassmannScalarPart_eq_augmentation]
    exact ((ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ).map_mul _ _).symm
  rw [hJ, ← hmarked.of_norm.sum_add_tsum_nat_add 1, Finset.sum_range_one, hk0, zero_add]
  exact tsum_congr hk

end TiltedIsing.Impl.Transfer
