-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordActivityIdeal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledCompensated
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledMap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityFromScalar
import Mathlib.Tactic

/-! # Scalar connected mass pays the finite field activity in all labelled orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries
open scoped FirstSourceGaussianBanach

private theorem allWord_activityLog_coeff
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (E : B →L[ℂ] D) (X : A → B) (x : A) (m : ℕ) (v : Fin m → A)
    (hX : AnalyticAt ℂ X x) (r : ℕ) :
    let f := firstSourceExternalMomentSeries (allWordLabelledJetContinuousMap E m).toLinearMap
      (allWordLabelledJet x m v X)
    coeff r (firstSourceOrdinaryLogSeries f) = allWordLabelledJet x m v
      (fun t => firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (X t)) r) := by
  intro f
  let M t := firstSourceExternalMomentSeries E.toLinearMap (X t)
  have hA (j : ℕ) : AnalyticAt ℂ (fun t => coeff j (M t)) x := by
    simp only [M,firstSourceExternalMomentSeries,coeff_mk,ContinuousLinearMap.coe_coe]
    exact ((E.analyticAt _).comp (hX.pow j)).const_smul (c := (j.factorial : ℂ)⁻¹)
  have hF : PowerSeries.mk (fun j => allWordLabelledJet x m v (fun t => coeff j (M t))) = f := by
    apply PowerSeries.ext
    intro j
    rw [coeff_mk]
    exact allWordLabelledJet_momentCoeff E x m v X hX j
  have he := allWordLabelledJet_connectedCoeff x m v M hA r
  dsimp only at he
  rw [hF] at he
  simpa only [firstSourceOrdinaryLogSeries,coeff_mk] using he.symm

private theorem allWord_activityField_norm_summable_of_augmentation
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (E : B →L[ℂ] D) (hE : E 1 = 1) (X : A → B) (x : A) (m : ℕ) (v : Fin m → A)
    (hX : AnalyticAt ℂ X x) (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε)
    (hAugNil : ∀ q : PowerSeries (AllWordLabelledJet D m),
      PowerSeries.map (allWordLabelledJetAlgebraMap ε m).toRingHom q = 0 → IsNilpotent q) :
    let log (r : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1)
    let π := (Algebra.ofId ℂ D).comp ε
    Summable (fun r => ‖allWordLabelledJet x m v (fun t => ε (log r t))‖) →
    Summable (fun r => ‖allWordLabelledJet x m v (fun t => log r t - π (log r t))‖) := by
  intro log π hScalar
  let ι := Algebra.ofId ℂ D
  let p := allWordLabelledJetAlgebraMap π m
  let e := allWordLabelledJetAlgebraMap ε m
  let i := allWordLabelledJetAlgebraMap ι m
  let F := allWordLabelledJetContinuousMap E m
  let Y := allWordLabelledJet x m v X
  let f := firstSourceExternalMomentSeries F.toLinearMap Y
  let L := firstSourceOrdinaryLogSeries f
  let M := PowerSeries.map p.toRingHom L
  let ιL : ℂ →L[ℂ] D := ⟨ι.toLinearMap,continuous_algebraMap ℂ D⟩
  have hF : F 1 = 1 := allWordLabelledJetContinuousMap_one E hE m
  have hf : coeff 0 f = 1 := by
    simp only [f,firstSourceExternalMomentSeries,coeff_mk,Nat.factorial_zero,
      Nat.cast_one,inv_one,pow_zero,one_smul]
    exact hF
  have hfNorm : Summable (fun r => ‖coeff r f‖) := by
    apply ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y).mul_left ‖F‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro r
    rw [show coeff r f = F (((r.factorial : ℂ)⁻¹) • Y^r) by
      simp only [f,firstSourceExternalMomentSeries,coeff_mk]
      exact (map_smul F ((r.factorial : ℂ)⁻¹) (Y^r)).symm]
    exact F.le_opNorm _
  have hπ (a b : D) : Commute (π a) b := Algebra.commutes (ε a) b
  have hp (a b : AllWordLabelledJet D m) : Commute (p a) b :=
    allWordLabelledJetAlgebraMap_central π hπ m a b
  have hComp (a : AllWordLabelledJet D m) : p a = i (e a) :=
    allWordLabelled_map_scalar_projection ε m a
  have hSection (a : AllWordLabelledJet ℂ m) : e (i a) = a :=
    allWordLabelled_map_scalar_section ε m a
  have hIdem (a : AllWordLabelledJet D m) : p (p a) = p a := by
    simp only [hComp,hSection]
  have hNil (q : PowerSeries (AllWordLabelledJet D m))
      (hq : PowerSeries.map p.toRingHom q = 0) : IsNilpotent q := by
    apply hAugNil
    have he : e.comp p = e := by
      apply AlgHom.ext
      intro a
      exact (congrArg e (hComp a)).trans (hSection (e a))
    have hz : PowerSeries.map (e.toRingHom.comp p.toRingHom) q = 0 := by
      rw [PowerSeries.map_comp,RingHom.comp_apply,hq,map_zero]
    exact (congrArg (fun f => PowerSeries.map f.toRingHom q) he).symm.trans hz
  have hA (r : ℕ) : AnalyticAt ℂ (log r) x :=
    vacuumPlanarSpatial_logOrder_analyticAt E hX (r+1)
  have hLog (r : ℕ) : coeff (r+1) L = allWordLabelledJet x m v (log r) :=
    allWord_activityLog_coeff E X x m v hX (r+1)
  have hM (r : ℕ) : coeff (r+1) M = allWordLabelledJetContinuousMap ιL m
      (allWordLabelledJet x m v (fun t => ε (log r t))) := by
    rw [show M = PowerSeries.map p.toRingHom L from rfl,coeff_map,hLog]
    change p (allWordLabelledJet x m v (log r)) = _
    rw [hComp,← allWordLabelledJet_mapAlgebra ε hε x m v (log r) (hA r)]
    exact allWordLabelledJetAlgebraMap_eq_linearMap ι m _
  have hM' : Summable (fun r => ‖coeff r M‖) := (summable_nat_add_iff 1).mp (by
    apply (hScalar.mul_left ‖allWordLabelledJetContinuousMap ιL m‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro r
    rw [hM]
    exact (allWordLabelledJetContinuousMap ιL m).le_opNorm _)
  have h := vacuumPlanarSpatial_centeredLog_norm_summable_of_scalarActivity p hp hIdem hNil f hf hfNorm hM'
  refine ((summable_nat_add_iff 1).mpr h).congr (fun r => congrArg norm ?_)
  have hπCont : Continuous π := ιL.continuous.comp hε
  rw [show L-M = L - PowerSeries.map p.toRingHom L from rfl,map_sub,coeff_map,hLog]
  change allWordLabelledJet x m v (log r) - p (allWordLabelledJet x m v (log r)) = _
  rw [← allWordLabelledJet_mapAlgebra π hπCont x m v (log r) (hA r)]
  exact (allWordLabelledJet_sub x m v (log r) (π ∘ log r) (hA r)
    ((⟨π.toLinearMap,hπCont⟩ : D →L[ℂ] D).analyticAt (log r x) |>.comp (hA r))).symm

noncomputable local instance allWordFieldMassSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

noncomputable local instance allWordFieldMassRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- Absolute scalar activity in all labelled subwords suffices for
absolute positive field activity on the same finite Grassmann section. -/
theorem allWord_fieldActivity_norm_summable_of_scalarActivity
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {n d : ℕ}
    (E : Algebra n →L[ℂ] Algebra d) (hE : E 1 = 1)
    (X : A → Algebra n) (x : A) (m : ℕ) (v : Fin m → A) (hX : AnalyticAt ℂ X x) :
    let log (r : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1)
    Summable (fun r => ‖allWordLabelledJet x m v (fun t => grassmannScalarPart d (log r t))‖) →
    Summable (fun r => ‖allWordLabelledJet x m v (fun t => vacuumPlanarSpatial_positivePart d (log r t))‖) := by
  intro log hScalar
  let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hScalar' : Summable (fun r => ‖allWordLabelledJet x m v (fun t => ε (log r t))‖) := by
    rw [grassmannScalarPart_eq_augmentation] at hScalar
    exact hScalar
  have h := @allWord_activityField_norm_summable_of_augmentation A (Algebra n) (Algebra d) _ _
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
    (FirstSourceGaussianBanach.externalComplete n)
    (FirstSourceGaussianBanach.externalRing d) (FirstSourceGaussianBanach.externalOne d)
    (FirstSourceGaussianBanach.externalAlgebra d) (FirstSourceGaussianBanach.externalComplete d)
    E hE X x m v hX ε hε (allWord_activity_isNilpotent_of_augmentationZero m) hScalar'
  refine h.congr (fun r => congrArg norm (congrArg (allWordLabelledJet x m v) (funext fun t => ?_)))
  simp only [vacuumPlanarSpatial_positivePart,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,grassmannScalarPart_eq_augmentation]
  rfl

end TiltedIsing.Impl.RG.Packet3

