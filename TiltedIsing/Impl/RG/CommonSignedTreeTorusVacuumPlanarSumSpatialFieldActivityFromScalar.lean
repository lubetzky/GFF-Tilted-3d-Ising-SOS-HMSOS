-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldScalarActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityNilpotence
import TiltedIsing.Impl.RG.JetKernelAnalyticHessianBound
import Mathlib.Tactic

/-! # Field activity evaluation from its scalar connected mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries
open scoped FirstSourceGaussianBanach RightActions Topology

noncomputable local instance fieldIdealTopology (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldIdealSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

noncomputable local instance fieldIdealNormedRing (n : ℕ) :
    NormedRing (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
  (fun (B : Type) [h : NormedRing B] => (inferInstance : NormedRing (VacuumPlanarSpatialLabelledJet B)))
    (Algebra n)

noncomputable local instance fieldIdealNormedAlgebra (n : ℕ) :
    NormedAlgebra ℂ (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
  (fun (B : Type) [h : NormedRing B] [h' : NormedAlgebra ℂ B] =>
    (inferInstance : NormedAlgebra ℂ (VacuumPlanarSpatialLabelledJet B))) (Algebra n)

local instance fieldIdealComplete (n : ℕ) :
    CompleteSpace (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
  (fun (B : Type) [h : UniformSpace B] [h' : CompleteSpace B] =>
    (inferInstance : CompleteSpace (VacuumPlanarSpatialLabelledJet B))) (Algebra n)

private theorem fieldActivity_norm_summable_of_augmentation
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (E : B →L[ℂ] D) (hE : E 1 = 1) (X : A → B) (x u v : A)
    (hX : AnalyticAt ℂ X x) (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε)
    (hAugNil : ∀ q : PowerSeries (VacuumPlanarSpatialLabelledJet D),
      PowerSeries.map (vacuumPlanarSpatial_labelledAlgMap ε).toRingHom q = 0 → IsNilpotent q) :
    let log (r : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1)
    let π := (Algebra.ofId ℂ D).comp ε
    Summable (fun r => ‖vacuumPlanarSpatial_labelledJet (fun t => ε (log r t)) x u v‖) →
    Summable (fun r => ‖vacuumPlanarSpatial_labelledJet
      (fun t => log r t - π (log r t)) x u v‖) := by
  intro log π hScalar
  let ι := Algebra.ofId ℂ D
  let p := vacuumPlanarSpatial_labelledAlgMap π
  let F := vacuumPlanarSpatial_labelledContinuousMap E
  let Y := vacuumPlanarSpatial_labelledJet X x u v
  let f := firstSourceExternalMomentSeries F.toLinearMap Y
  let L := firstSourceOrdinaryLogSeries f
  let M := PowerSeries.map p.toRingHom L
  let εL : D →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ιL : ℂ →L[ℂ] D := ⟨ι.toLinearMap,continuous_algebraMap ℂ D⟩
  have hει (a : ℂ) : ε (ι a) = a := ε.commutes a
  have hF : F 1 = 1 := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · exact hE
    all_goals exact map_zero E
  have hf : coeff 0 f = 1 := by
    simp only [f, firstSourceExternalMomentSeries, coeff_mk, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, one_smul]
    exact hF
  have hfNorm : Summable (fun r => ‖coeff r f‖) := by
    apply ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y).mul_left ‖F‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro r
    rw [show coeff r f = F (((r.factorial : ℂ)⁻¹) • Y^r) by
      simp only [f, firstSourceExternalMomentSeries, coeff_mk]
      exact (map_smul F ((r.factorial : ℂ)⁻¹) (Y^r)).symm]
    exact F.le_opNorm _
  have hπ : ∀ a b, Commute (π a) b := fun a b => Algebra.commutes (ε a) b
  have hp : ∀ a b, Commute (p a) b := vacuumPlanarSpatial_labelledAlgMap_central π hπ
  have hidem (a) : p (p a) = p a := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      change ι (ε (ι (ε _))) = ι (ε _) <;> rw [hει]
  have hNil (q : PowerSeries (VacuumPlanarSpatialLabelledJet D))
      (hq : PowerSeries.map p.toRingHom q = 0) : IsNilpotent q := by
    let e := vacuumPlanarSpatial_labelledAlgMap ε
    have he : e.comp p = e := by
      apply AlgHom.ext
      intro a
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
        change ε (ι (ε _)) = ε _ <;> exact hει _
    have hmap : PowerSeries.map e.toRingHom q = 0 := by
      rw [← he]
      change PowerSeries.map (e.toRingHom.comp p.toRingHom) q = 0
      rw [PowerSeries.map_comp, RingHom.comp_apply, hq, map_zero]
    exact hAugNil q hmap
  have hlog (r) : coeff (r+1) L = vacuumPlanarSpatial_labelledJet (log r) x u v := by
    rw [show L = firstSourceOrdinaryLogSeries f from rfl, firstSourceOrdinaryLogSeries, coeff_mk]
    exact (vacuumPlanarSpatial_labelledJet_momentLogCoeff E X x u v hX (r+1)).symm
  have hM (r) : coeff (r+1) M = vacuumPlanarSpatial_labelledContinuousMap ιL
      (vacuumPlanarSpatial_labelledJet (fun t => ε (log r t)) x u v) := by
    have hmap := vacuumPlanarSpatial_labelledJet_map εL (log r) x u v
      (vacuumPlanarSpatial_logOrder_analyticAt E hX (r+1))
    change vacuumPlanarSpatial_labelledJet (fun t => ε (log r t)) x u v = _ at hmap
    rw [hmap, show M = PowerSeries.map p.toRingHom L from rfl, coeff_map, hlog]
    rfl
  have hM' : Summable (fun r => ‖coeff r M‖) := (summable_nat_add_iff 1).mp (by
    apply (hScalar.mul_left ‖vacuumPlanarSpatial_labelledContinuousMap ιL‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro r
    rw [hM]
    exact (vacuumPlanarSpatial_labelledContinuousMap ιL).le_opNorm _)
  have h := vacuumPlanarSpatial_centeredLog_norm_summable_of_scalarActivity p hp hidem hNil f hf hfNorm hM'
  refine ((summable_nat_add_iff 1).mpr h).congr (fun r => congrArg norm ?_)
  have hπCont : Continuous π := ιL.continuous.comp εL.continuous
  have he := vacuumPlanarSpatial_labelledJet_centeredLogCoeff E π hπCont X x u v hX (r+1)
  change _ = coeff (r+1) (L-M) at he
  exact he.symm

/-- Scalar connected mass in all four labelled source slots supplies the
positive native activity mass of a finite Grassmann moment. The number of
retained modes imposes no extra smallness condition on the scalar series. -/
theorem vacuumPlanarSpatial_labelledFieldActivity_norm_summable_of_scalarActivity
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {m n : ℕ}
    (E : Algebra m →L[ℂ] Algebra n) (hE : E 1 = 1)
    (X : A → Algebra m) (x u v : A) (hX : AnalyticAt ℂ X x) :
    let log (r : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1)
    Summable (fun r => ‖vacuumPlanarSpatial_labelledJet
      (fun t => grassmannScalarPart n (log r t)) x u v‖) →
    Summable (fun r => ‖vacuumPlanarSpatial_labelledJet
      (fun t => vacuumPlanarSpatial_positivePart n (log r t)) x u v‖) := by
  intro log hScalar
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hScalar' : Summable (fun r => ‖vacuumPlanarSpatial_labelledJet
      (fun t => ε (log r t)) x u v‖) := by
    rw [grassmannScalarPart_eq_augmentation] at hScalar
    exact hScalar
  have h := @fieldActivity_norm_summable_of_augmentation A (Algebra m) (Algebra n) _ _
    (FirstSourceGaussianBanach.externalRing m) (FirstSourceGaussianBanach.externalAlgebra m)
    (FirstSourceGaussianBanach.externalComplete m)
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalOne n)
    (FirstSourceGaussianBanach.externalAlgebra n) (FirstSourceGaussianBanach.externalComplete n)
    E hE X x u v hX ε hε vacuumPlanarSpatial_labelledActivity_isNilpotent_of_augmentationZero
    hScalar'
  refine h.congr (fun r => congrArg norm (congrArg
    (fun f => vacuumPlanarSpatial_labelledJet f x u v) (funext fun t => ?_)))
  simp only [vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, grassmannScalarPart_eq_augmentation]
  rfl

/-- A common absolute disc bound on the scalar connected orders suffices
to evaluate the labelled positive field activity at one. The field part
is recovered from the original Grassmann moment on the same source disc. -/
theorem vacuumPlanarSpatial_fieldActivity_hasSum_of_scalarDisc
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {m n : ℕ}
    (E : Algebra m →L[ℂ] Algebra n) (hE : E 1 = 1)
    (X : A → Algebra m) (u v : A) (N : ℕ) (hN : ∀ t, X t^N = 0)
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hB : Summable B) :
    let f (r : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1)
    let c (r : ℕ) (t : A) := grassmannScalarPart n (f r t)
    let Z (t : A) := E (NormedSpace.exp (X t))
    (∀ t, ‖t‖ < R → AnalyticAt ℂ X t) →
    (∀ r t, ‖t‖ < R → ‖c r t‖ ≤ B r) →
    grassmannScalarPart n (Z 0) ≠ 0 →
    (∀ᶠ t in 𝓝 0, GrassmannEven (Z t)) →
    HasSum (fun r => vacuumPlanarSpatial_labelledJet
      (fun t => vacuumPlanarSpatial_positivePart n (f r t)) 0 u v)
      (vacuumPlanarSpatial_labelledJet
        (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart n (Z t))⁻¹ • Z t)) 0 u v) := by
  intro f c Z hX hbound hbase heven
  let ψ := (grassmannScalarPart n).toContinuousLinearMap
  have han (r : ℕ) (t : A) (ht : t ∈ Metric.ball 0 R) : AnalyticAt ℂ (c r) t :=
    (ψ.analyticAt _).comp (vacuumPlanarSpatial_logOrder_analyticAt E
      (hX t (by simpa only [Metric.mem_ball,dist_zero_right] using ht)) (r+1))
  have hDisc (r : ℕ) (t : A) (ht : t ∈ Metric.ball 0 R) : ‖c r t‖ ≤ B r :=
    hbound r t (by simpa only [Metric.mem_ball,dist_zero_right] using ht)
  have hFirst (r : ℕ) : ‖fderiv ℂ (c r) 0‖ ≤ 2 * B r / R :=
    jetAnalytic_fderiv_norm_le_of_ball_bound _ _ _ _ hR
      (fun t ht => (han r t ht).differentiableAt.differentiableWithinAt) (hDisc r)
  have hPosition (a : A) : Summable (fun r => ‖fderiv ℂ (c r) 0 a‖) := by
    apply (((hB.mul_left 2).div_const R).mul_right ‖a‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    exact ((fderiv ℂ (c r) 0).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (hFirst r) (norm_nonneg a))
  let ev := ContinuousLinearMap.apply ℂ ℂ v
  have hMixed : Summable (fun r => ‖fderiv ℂ (fun t => fderiv ℂ (c r) t v) 0 u‖) := by
    apply ((((hB.mul_left 16).div_const (R^2)).mul_left ‖ev‖).mul_right ‖u‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro r
    let H := fderiv ℂ (fderiv ℂ (c r)) 0
    have hH : ‖H‖ ≤ 16 * B r / R^2 :=
      jetAnalytic_hessian_norm_le_of_ball_bound (c r) 0 R (B r) hR (han r) (hDisc r)
    have hd := (han r 0 (Metric.mem_ball_self hR)).fderiv.differentiableAt.hasFDerivAt
    have hcomp := ev.hasFDerivAt.comp (0 : A) hd
    change ‖fderiv ℂ (ev ∘ fderiv ℂ (c r)) 0 u‖ ≤ _
    rw [hcomp.fderiv]
    exact ((ev.comp H).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_comp_le ev H).trans
        (mul_le_mul_of_nonneg_left hH (norm_nonneg ev))) (norm_nonneg u))
  have hScalar : Summable (fun r => ‖vacuumPlanarSpatial_labelledJet (c r) 0 u v‖) :=
    vacuumPlanarSpatial_labelledJet_norm_summable _
      (hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => hDisc r 0 (Metric.mem_ball_self hR)))
      (hPosition v) (hPosition u) hMixed
  have hX₀ := hX 0 (by simpa only [norm_zero] using hR)
  exact vacuumPlanarSpatial_fieldActivity_hasSum E hE X 0 u v hX₀ N hN hbase heven
    (vacuumPlanarSpatial_labelledFieldActivity_norm_summable_of_scalarActivity E hE X 0 u v hX₀ hScalar)

end TiltedIsing.Impl.RG.Packet3

