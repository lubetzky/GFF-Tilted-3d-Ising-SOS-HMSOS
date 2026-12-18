-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBasedReadout
import Mathlib.Tactic

/-! # Actual moment factorization from the four positive labelled coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- The mixed readout of a based logarithm depends only on the four
labelled scalar coordinates at its base point. -/
theorem vacuumPlanarSpatial_labelledJet_basedLog_congr
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f : A → ℂ) (g : B → ℂ) (x u v : A) (y a b : B)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) (h₀ : f x ≠ 0)
    (h : vacuumPlanarSpatial_labelledJet f x u v = vacuumPlanarSpatial_labelledJet g y a b) :
    sourceDirectionalDerivative [u,v] (fun t => Complex.log (f t / f x)) x =
      sourceDirectionalDerivative [a,b] (fun t => Complex.log (g t / g y)) y := by
  have hBase : f x = g y := congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.fst.fst) h
  have hFirst : sourceDirectionalDerivative [u] f x = sourceDirectionalDerivative [a] g y :=
    congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.snd.fst) h
  have hSecond : sourceDirectionalDerivative [v] f x = sourceDirectionalDerivative [b] g y :=
    congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.fst.snd) h
  have hMixed : sourceDirectionalDerivative [u,v] f x = sourceDirectionalDerivative [a,b] g y :=
    congrArg (fun z : VacuumPlanarSpatialLabelledJet ℂ => z.snd.snd) h
  rw [vacuumPlanar_basedLog_directional_two_of_analyticAt hf h₀,
    vacuumPlanar_basedLog_directional_two_of_analyticAt hg (hBase ▸ h₀), hBase, hFirst, hSecond, hMixed]

/-- Scalar multiplication by a labelled scalar jet commutes with the
coefficientwise extension of a complex linear map. -/
theorem vacuumPlanarSpatial_labelledMap_scalar_mul
    {B D : Type*} [Ring B] [Algebra ℂ B] [Ring D] [Algebra ℂ D]
    (E : B →ₗ[ℂ] D) (c : VacuumPlanarSpatialLabelledJet ℂ) (y : VacuumPlanarSpatialLabelledJet B) :
    vacuumPlanarSpatial_labelledMap E (vacuumPlanarSpatial_labelledAlgMap (Algebra.ofId ℂ B) c * y) =
      vacuumPlanarSpatial_labelledAlgMap (Algebra.ofId ℂ D) c * vacuumPlanarSpatial_labelledMap E y := by
  let a := algebraMap ℂ B
  let b := algebraMap ℂ D
  have h (r : ℂ) (x : B) : E (a r * x) = b r * E x := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · exact h c.fst.fst y.fst.fst
  · change E (a c.fst.fst * y.fst.snd + a c.fst.snd * y.fst.fst) =
      b c.fst.fst * E y.fst.snd + b c.fst.snd * E y.fst.fst
    simp only [map_add, h]
  · change E (a c.fst.fst * y.snd.fst + a c.snd.fst * y.fst.fst) =
      b c.fst.fst * E y.snd.fst + b c.snd.fst * E y.fst.fst
    simp only [map_add, h]
  · change E ((a c.fst.fst * y.snd.snd + a c.fst.snd * y.snd.fst) +
      (a c.snd.fst * y.fst.snd + a c.snd.snd * y.fst.fst)) =
      (b c.fst.fst * E y.snd.snd + b c.fst.snd * E y.snd.fst) +
      (b c.snd.fst * E y.fst.snd + b c.snd.snd * E y.fst.fst)
    simp only [map_add, h]

/-- The constant two-source jet of a central element commutes with
all labelled jets. -/
theorem vacuumPlanarSpatial_labelledConstant_commute
    {B : Type*} [Ring B] [Algebra ℂ B] (c : B) (hc : ∀ b, Commute c b)
    (y : VacuumPlanarSpatialLabelledJet B) :
    let C : VacuumPlanarSpatialLabelledJet B := ⟨⟨c,0⟩,⟨0,0⟩⟩
    Commute C y := by
  intro C
  change C * y = y * C
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · exact hc y.fst.fst
  · change c*y.fst.snd+0*y.fst.fst = y.fst.fst*0+y.fst.snd*c
    simp only [mul_zero, zero_mul, add_zero, zero_add, (hc _).eq]
  · change c*y.snd.fst+0*y.fst.fst = y.fst.fst*0+y.snd.fst*c
    simp only [mul_zero, zero_mul, add_zero, zero_add, (hc _).eq]
  · change (c*y.snd.snd+0*y.snd.fst)+(0*y.fst.snd+0*y.fst.fst) =
      (y.fst.fst*0+y.fst.snd*0)+(y.snd.fst*0+y.snd.snd*c)
    simp only [mul_zero, zero_mul, add_zero, zero_add, (hc _).eq]

/-- Dividing by the scalar moment in an analytic neighbourhood
cancels its factor on the labelled jet. -/
theorem vacuumPlanarSpatial_labelledJet_normalize_of_factor
    {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε) (Y : A → D) (x u v : A)
    (hY : AnalyticAt ℂ Y x) (h₀ : ε (Y x) ≠ 0) (B : VacuumPlanarSpatialLabelledJet D) :
    let π := (Algebra.ofId ℂ D).comp ε
    let T := vacuumPlanarSpatial_labelledJet Y x u v
    T = vacuumPlanarSpatial_labelledAlgMap π T * B →
      vacuumPlanarSpatial_labelledJet (fun t => (ε (Y t))⁻¹ • Y t) x u v = B := by
  intro π T hFactor
  let ι := Algebra.ofId ℂ D
  let εL : D →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ιL : ℂ →L[ℂ] D := Algebra.linearMap ℂ D |>.mkContinuous ‖(1 : D)‖ (fun s => by
    rw [Algebra.coe_linearMap, Algebra.algebraMap_eq_smul_one, norm_smul, mul_comm])
  let a (t : A) := ε (Y t)
  let Q (t : A) := (a t)⁻¹ • Y t
  have ha : AnalyticAt ℂ a x := (εL.analyticAt _).comp hY
  have hQ : AnalyticAt ℂ Q x := (ha.inv h₀).smul hY
  have ha' : AnalyticAt ℂ (ιL ∘ a) x := (ιL.analyticAt _).comp ha
  have hIdentity : (fun t => (ιL ∘ a) t * Q t) =ᶠ[𝓝 x] Y := by
    filter_upwards [ha.continuousAt.eventually_ne h₀] with t ht
    change algebraMap ℂ D (a t) * ((a t)⁻¹ • Y t) = Y t
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  have hScalar : vacuumPlanarSpatial_labelledJet (ιL ∘ a) x u v =
      vacuumPlanarSpatial_labelledAlgMap π T :=
    (vacuumPlanarSpatial_labelledJet_map ιL a x u v ha).trans
      (congrArg (vacuumPlanarSpatial_labelledMap ιL.toLinearMap)
        (vacuumPlanarSpatial_labelledJet_map εL Y x u v hY))
  have hProduct : vacuumPlanarSpatial_labelledAlgMap π T * vacuumPlanarSpatial_labelledJet Q x u v = T := by
    rw [← hScalar, ← vacuumPlanarSpatial_labelledJet_mul _ _ _ _ _ ha' hQ]
    exact vacuumPlanarSpatial_labelledJet_congr u v hIdentity
  have hUnit : IsUnit (vacuumPlanarSpatial_labelledAlgMap π T) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit (algebraMap ℂ D (ε (Y x)))
    exact (isUnit_iff_ne_zero.mpr h₀).map (algebraMap ℂ D)
  exact hUnit.mul_right_inj.mp (hProduct.trans hFactor)

/-- If the four positive-degree coefficient sums exist at activity one,
the actual finite exponential moment has their exponent as its labelled
nonconstant factor. The scalar factor is the augmentation of the actual
moment. Its value is obtained from the exponential series. -/
theorem vacuumPlanarSpatial_labelledActivity_moment_factor
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (E : B →L[ℂ] D) (hE : E 1 = 1) (π : D →ₐ[ℂ] D) (hπ : Continuous π)
    (hc : ∀ a b, Commute (π a) b) (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x)
    (N : ℕ) (hN : ∀ t, f t ^ N = 0) (Z : VacuumPlanarSpatialLabelledJet D) :
    let log (t : A) := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (f t))
    let a (r : ℕ) := vacuumPlanarSpatial_labelledJet (fun t => log t (r+1) - π (log t (r+1))) x u v
    let Y := vacuumPlanarSpatial_labelledJet (fun t => E (NormedSpace.exp (f t))) x u v
    Summable (fun r => ‖a r‖) → HasSum a Z →
      Y = vacuumPlanarSpatial_labelledAlgMap π Y * NormedSpace.exp Z := by
  intro log a Y hAbs hSum
  let F := vacuumPlanarSpatial_labelledContinuousMap E
  let X := vacuumPlanarSpatial_labelledJet f x u v
  let proj := vacuumPlanarSpatial_labelledAlgMap π
  let εL : D →L[ℂ] D := ⟨π.toLinearMap,hπ⟩
  have hproj : Continuous proj := (vacuumPlanarSpatial_labelledContinuousMap εL).continuous
  let L := firstSourceOrdinaryLogSeries (firstSourceExternalMomentSeries F.toLinearMap X)
  let P := L - PowerSeries.map proj.toRingHom L
  have hP (r : ℕ) : a r = PowerSeries.coeff (r+1) P :=
    vacuumPlanarSpatial_labelledJet_centeredLogCoeff E π hπ f x u v hf (r+1)
  have hzero : PowerSeries.coeff 0 P = 0 := by
    have h : PowerSeries.coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero _
    simp only [P, map_sub, PowerSeries.coeff_map, h, map_zero, sub_zero]
  have hS : HasSum (fun n => PowerSeries.coeff n P) Z := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, hzero, sub_zero]
    exact hSum.congr_fun (fun n => (hP n).symm)
  have hAbs' : Summable (fun n => ‖PowerSeries.coeff n P‖) :=
    (summable_nat_add_iff 1).mp (hAbs.congr (fun n => congrArg norm (hP n)))
  have hF : F 1 = 1 := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · exact hE
    all_goals exact map_zero E
  have hFactor := vacuumPlanarSpatial_functional_centered_eval_of_summable F hF X proj
    (vacuumPlanarSpatial_labelledAlgMap_central π hc) hproj hAbs'
  change proj (F (NormedSpace.exp X)) * NormedSpace.exp (∑' n, PowerSeries.coeff n P) =
    F (NormedSpace.exp X) at hFactor
  have hY : Y = F (NormedSpace.exp X) :=
    vacuumPlanarSpatial_labelledJet_evaluatedMoment E f x u v hf N hN
  rw [hY, ← hS.tsum_eq]
  exact hFactor.symm

end TiltedIsing.Impl.RG.Packet3

