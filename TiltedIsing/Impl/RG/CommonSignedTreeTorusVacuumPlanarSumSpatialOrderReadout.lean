-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumContactCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowLogSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.RG.JetKernelAnalyticHessianBound
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Reading the native mixed coefficient on the local source disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance vacuumPlanarOrderReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarOrderReadoutSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem powerSeries_coeff_pow_analyticAt
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B]
    (f : X → PowerSeries B) (x : X)
    (h : ∀ j, AnalyticAt ℂ (fun t => PowerSeries.coeff j (f t)) x)
    (r k : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff k ((f t)^r)) x := by
  induction r generalizing k with
  | zero =>
    simpa only [pow_zero] using (analyticAt_const (v := (PowerSeries.coeff k (1 : PowerSeries B))))
  | succ r ih =>
    simp only [pow_succ, PowerSeries.coeff_mul]
    apply Finset.analyticAt_fun_sum
    intro a _
    exact (ih a.1).fun_mul (h a.2)

/-- Each ordinary connected order is a finite analytic expression in the
insertion, even when the insertion is only analytic on a source
neighbourhood. This applies to the corrected finite-volume interaction. -/
theorem vacuumPlanarSpatial_logOrder_analyticAt
    {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
    (F : A →L[ℂ] B) {Y : X → A} {x : X} (hY : AnalyticAt ℂ Y x) (k : ℕ) :
    AnalyticAt ℂ (fun t => firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap (Y t)) k) x := by
  let f (t : X) := firstSourceExternalMomentSeries F.toLinearMap (Y t) - 1
  have h (j : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff j (f t)) x := by
    let a : ℂ := (j.factorial : ℂ)⁻¹
    have hF : AnalyticAt ℂ (fun t => F (Y t ^ j)) x :=
      (F.analyticAt _).comp (hY.fun_pow j)
    have hh := hF.fun_const_smul (c := a)
    simp only [f, map_sub, firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
    exact hh.sub analyticAt_const
  unfold firstSourceOrdinaryLogCoefficient
  apply Finset.analyticAt_fun_sum
  intro r _
  exact (powerSeries_coeff_pow_analyticAt f x h r k).fun_const_smul

/-- A locally normal sum of the native orders yields the mixed readout of
the based logarithm of its actual finite Gaussian moment. Source
analyticity is required only inside the disc on which the bound holds. -/
theorem vacuumPlanarSpatial_basedLog_twoReadout_eq_orders_of_localDisc
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (Y : X → Algebra n)
    (R : ℝ) (hR : 0 < R) (a b : X) (B : ℕ → ℝ) (hB : Summable B) :
    let F := gaussianCovarianceFunctional H
    let c (k : ℕ) (t : X) :=
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F (Y t)) (k+1)
    (∀ t, ‖t‖ < R → AnalyticAt ℂ Y t) →
    (∀ k t, ‖t‖ < R → ‖c k t‖ ≤ B k) →
    let Z (t : X) := F (NormedSpace.exp (Y t))
    (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,b] (fun t => Complex.log (Z t / Z 0)) 0 =
      ∑' k, (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,b] (c k) 0 := by
  intro F c hAnalytic hBound Z
  let U := Metric.ball (0 : X) (R/2)
  let L := ContinuousLinearMap.apply ℂ ℂ b
  have hhalf : 0 < R/2 := half_pos hR
  have hInside {x : X} (hx : x ∈ U) {y : X} (hy : y ∈ Metric.ball x (R/2)) :
      ‖y‖ < R := by
    have hx' : dist x 0 < R/2 := hx
    have hy' : dist y x < R/2 := hy
    simpa only [dist_zero_right, add_halves] using (dist_triangle y x 0).trans_lt
      (add_lt_add hy' hx')
  have hA (k : ℕ) (t : X) (ht : ‖t‖ < R) : AnalyticAt ℂ (c k) t :=
    vacuumPlanarSpatial_logOrder_analyticAt F.toContinuousLinearMap (hAnalytic t ht) (k+1)
  have hAU (k : ℕ) (t : X) (ht : t ∈ U) : AnalyticAt ℂ (c k) t :=
    hA k t (hInside ht (Metric.mem_ball_self hhalf))
  have hFirst k x (hx : x ∈ U) : ‖fderiv ℂ (c k) x‖ ≤ 2 * B k / (R/2) :=
    jetAnalytic_fderiv_norm_le_of_ball_bound _ _ _ _ hhalf
      (fun y hy => (hA k y (hInside hx hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => hBound k y (hInside hx hy))
  have hSecond k x (hx : x ∈ U) :
      ‖fderiv ℂ (fun y => fderiv ℂ (c k) y b) x‖ ≤ ‖L‖ * (16 * B k / (R/2)^2) := by
    have he : (fun y => fderiv ℂ (c k) y b) = L ∘ fderiv ℂ (c k) := rfl
    have hH := jetAnalytic_hessian_norm_le_of_ball_bound (c k) x (R/2) (B k) hhalf
      (fun y hy => hA k y (hInside hx hy)) (fun y hy => hBound k y (hInside hx hy))
    have hcomp := L.hasFDerivAt.comp x (hAU k x hx).fderiv.differentiableAt.hasFDerivAt
    rw [he, hcomp.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hH (norm_nonneg _))
  exact vacuumPlanarWindow_basedLog_twoReadout_eq_orders_of_localBounds H Y U Metric.isOpen_ball
    (convex_ball (0 : X) (R/2)).isPreconnected (Metric.mem_ball_self hhalf) a b
    (fun k => 2 * B k / (R/2)) (fun k => ‖L‖ * (16 * B k / (R/2)^2))
    ((hB.mul_left 2).div_const _) (((hB.mul_left 16).div_const _).mul_left _)
    (fun t ht => hB.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => hBound k t (hInside ht (Metric.mem_ball_self hhalf))))
    (fun k t ht => (hAU k t ht).differentiableAt)
    (fun k t ht => L.differentiableAt.comp t (hAU k t ht).fderiv.differentiableAt)
    hFirst hSecond

/-- The exact normalized finite polynomial has the mixed native
readout of its connected orders. Normality is needed on a common
source disc, including the unary term. The constant removed by
normalization is the vacuum of this polynomial. -/
theorem vacuumPlanarSpatial_normalized_twoReadout_eq_nativeOrders_of_localDisc
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (Z : X → Algebra n)
    (hZ : AnalyticAt ℂ Z 0)
    (heven : ∀ᶠ t in 𝓝 (0 : X), GrassmannEven (Z t))
    (hne : grassmannScalarPart n (Z 0) ≠ 0)
    (R : ℝ) (hR : 0 < R) (a b : X) (B : ℕ → ℝ) (hB : Summable B) :
    let aug := grassmannScalarPart n
    let Y (t : X) := finiteVolumeConnectedInteraction ((aug (Z t))⁻¹ • Z t)
    let F := gaussianCovarianceFunctional H
    let c (k : ℕ) (t : X) :=
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F (Y t)) (k+1)
    (∀ k t, ‖t‖ < R → ‖c k t‖ ≤ B k) →
    let ratio (t : X) := F (IsNilpotent.exp (Y t))
    (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,b] (fun t => Complex.log (ratio t / ratio 0)) 0 =
      ∑' k, (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,b] (c k) 0 := by
  intro aug Y F c hBound ratio
  have haug : AnalyticAt ℂ (fun t => aug (Z t)) 0 :=
    (aug.toContinuousLinearMap.analyticAt _).comp hZ
  obtain ⟨δ,hδ,hLocal⟩ := Metric.eventually_nhds_iff.mp
    (hZ.eventually_analyticAt.and (haug.continuousAt.eventually_ne hne))
  let S := min R δ
  have hS : 0 < S := lt_min hR hδ
  have hA (t : X) (ht : ‖t‖ < S) : AnalyticAt ℂ Y t := by
    obtain ⟨hZt,hne'⟩ := hLocal (show dist t 0 < δ by
      rw [dist_zero_right]
      exact ht.trans_le (min_le_right _ _))
    have hscalar : AnalyticAt ℂ (fun x => (aug (Z x))⁻¹) t :=
      ((aug.toContinuousLinearMap.analyticAt _).comp hZt).inv hne'
    let L : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
    have hnormalized : AnalyticAt ℂ (fun x => (aug (Z x))⁻¹ • Z x) t := by
      refine (((L.analyticAt _).comp hscalar).fun_mul hZt).congr
        (Eventually.of_forall fun x => ?_)
      change algebraMap ℂ (Algebra n) (aug (Z x))⁻¹ * Z x = _
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    unfold Y finiteVolumeConnectedInteraction
    apply Finset.analyticAt_fun_sum
    intro k _
    let c : ℂ := (-1) ^ (k - 1) / (k : ℂ)
    have hp := (hnormalized.fun_sub (analyticAt_const (v := (1 : Algebra n)))).fun_pow k
    refine ((analyticAt_const (v := algebraMap ℂ (Algebra n) c)).fun_mul hp).congr
      (Eventually.of_forall fun x => ?_)
    change algebraMap ℂ (Algebra n) c * _ = c • _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  have hRead := vacuumPlanarSpatial_basedLog_twoReadout_eq_orders_of_localDisc H Y S hS a b B hB
    hA (fun k t ht => hBound k t (ht.trans_le (min_le_left _ _)))
  let f (t : X) := F (NormedSpace.exp (Y t))
  have hRatio : ratio =ᶠ[𝓝 0] f := by
    filter_upwards [heven, haug.continuousAt.eventually_ne hne] with t he hn
    let U := (aug (Z t))⁻¹ • Z t
    have hscalar : aug U = 1 := by
      change aug ((aug (Z t))⁻¹ • Z t) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
    obtain ⟨⟨q,hq⟩,_⟩ := finiteVolume_exp_connectedInteraction U (he.smul _) hscalar
    change Y t ^ q = 0 at hq
    let vacuumPlanarOrderReadoutRat : NormedAlgebra ℚ (Algebra n) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    change F (IsNilpotent.exp (Y t)) = F (NormedSpace.exp (Y t))
    congr 1
    rw [IsNilpotent.exp_eq_sum hq, NormedSpace.exp_eq_tsum_rat]
    exact (tsum_eq_sum (s := Finset.range q) fun k hk => by
      have hqk : q ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
      rw [pow_eq_zero_of_le hqk hq, smul_zero]).symm
  have hLog : (fun t => Complex.log (ratio t / ratio 0)) =ᶠ[𝓝 0]
      fun t => Complex.log (f t / f 0) := by
    filter_upwards [hRatio] with t ht
    rw [ht, hRatio.eq_of_nhds]
  have hFirst :
      (fun t => fderiv ℂ (fun x => Complex.log (ratio x / ratio 0)) t b) =ᶠ[𝓝 0]
        fun t => fderiv ℂ (fun x => Complex.log (f x / f 0)) t b :=
    (hLog.fderiv (𝕜 := ℂ)).mono fun _ he => congrArg (fun D : X →L[ℂ] ℂ => D b) he
  rw [show sourceDirectionalDerivative [a,b] (fun t => Complex.log (ratio t / ratio 0)) 0 =
      sourceDirectionalDerivative [a,b] (fun t => Complex.log (f t / f 0)) 0 by
    simp only [sourceDirectionalDerivative, hFirst.fderiv_eq]]
  exact hRead

end TiltedIsing.Impl.RG.Packet3

