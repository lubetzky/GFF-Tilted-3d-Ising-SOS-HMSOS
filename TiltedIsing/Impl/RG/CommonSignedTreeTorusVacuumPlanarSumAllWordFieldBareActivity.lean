-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordWindowDisc
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldActivityMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordDiscJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeFieldPolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNativeActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import Mathlib.Tactic

/-! # Bare field activity on the absorbed site window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable local instance allWordBareFieldRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordBareFieldSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The scalar activity disc controls the full labelled coordinate of the
site-window field logarithm at activity one. -/
theorem allWord_fieldBareWindow_hasSum_orders_of_scalarDisc
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
    (W : Finset HexVertex) {n d : ℕ} (loc : HexVertex → Fin n)
    (C : Matrix (Fin n) (Fin n) ℂ) (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (hI : I.Nonempty)
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hSumB : Summable B) :
    let Y t := ∑ P ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w marks t) P
    let J := ExteriorAlgebra.map (LinearMap.id.prod emit)
    let v := allWordCoordinateDirection (m+1)
    let scalar (r : ℕ) t := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (Y t)) (r+1)
    let field (r : ℕ) t := (monomialBasis d).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (J (Y t))) (r+1))
    let Z t := finiteVolumeShellMoment C LinearMap.id emit (NormedSpace.exp (Y t))
    let read t := (monomialBasis d).coord I
      (finiteVolumeConnectedInteraction ((grassmannScalarPart d (Z t))⁻¹ • Z t))
    (∀ r t, ‖t‖ < R → ‖scalar r t‖ ≤ B r) →
    gaussianCovarianceFunctional C (NormedSpace.exp (Y 0)) ≠ 0 →
    HasSum (fun r => iteratedFDeriv ℂ (m+1) (field r) 0 v)
      (iteratedFDeriv ℂ (m+1) read 0 v) := by
  intro Y J v scalar field Z read hMajor hBase
  let F := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id emit
  let coeffField (r : ℕ) (t : Fin (m+1) → ℂ) :=
    (monomialBasis d).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap (Y t)) (r+1))
  have hSeries (t : Fin (m+1) → ℂ) : firstSourceExternalMomentSeries F.toLinearMap (Y t) =
      firstSourceExternalMomentSeries (externalCovarianceFunctional C) (J (Y t)) := by
    apply PowerSeries.ext
    intro k
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
    apply congrArg (((k.factorial : ℂ)⁻¹) • ·)
    rw [← map_pow]
    rfl
  have hX : ∀ t, AnalyticAt ℂ Y t :=
    allWord_outerInsertion_analyticAt D β ξ w marks W loc
  have hScalar := allWordLabelledJet_norm_summable_of_disc 0 (m+1) v scalar R hR B hSumB
    (fun r t _ => vacuumPlanarSpatial_logOrder_analyticAt
      (gaussianCovarianceFunctional C).toContinuousLinearMap (hX t) (r+1))
    (fun r t ht => hMajor r t (by simpa [Metric.mem_ball,dist_zero_right] using ht))
  let c (r : ℕ) t := firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries F.toLinearMap (Y t)) (r+1)
  have hScalarEq (r : ℕ) (t : Fin (m+1) → ℂ) :
      grassmannScalarPart d (c r t) = scalar r t :=
    fieldNativeActivity_scalarLogCoeff C emit (Y t) (r+1)
  have hF : F 1 = 1 := vacuumPlanarSpatial_shellMomentLinear_one C _ _
  have hBase' : grassmannScalarPart d (Z 0) ≠ 0 := by
    unfold Z
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
    exact hBase
  have hAbs := allWord_fieldActivity_norm_summable_of_scalarActivity F hF Y 0 (m+1) v (hX 0)
    (hScalar.congr fun r => congrArg norm
      (congrArg (allWordLabelledJet 0 (m+1) v) (funext (hScalarEq r)).symm))
  let N := (grassmannEvenPositiveSupports n).card+1
  have hN t : Y t ^ N = 0 := vacuumPlanarSpatial_outerInsertion_pow_eq_zero W loc
    (physicalT3PlanarLabelledWindowAmplitude D β ξ w marks t)
  have hEven t : GrassmannEven (Z t) := shellMoment_even C LinearMap.id emit
    (allWordPlanarWindowPolynomial_even D β ξ w marks W loc t)
  have hActivity := allWord_fieldActivity_hasSum_of_mass F hF Y 0 (m+1) v (hX 0) N hN
    hBase' (Filter.Eventually.of_forall hEven) hAbs
  let L := ((monomialBasis d).coord I).toContinuousLinearMap
  let p : AllWordLabelledJet (Algebra d) (m+1) →L[ℂ] ℂ :=
    L.comp (allWordNativeFieldTop (m+1))
  have hOne : L 1 = 0 := by
    change (monomialBasis d).coord I 1 = 0
    rw [← monomialBasis_empty d, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hI.ne_empty]
  have hPos (y : Algebra d) : L (vacuumPlanarSpatial_positivePart d y) = L y := by
    change L (vacuumPlanarSpatial_positivePart d y) = L y
    simp only [vacuumPlanarSpatial_positivePart,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,Algebra.linearMap_apply]
    rw [Algebra.algebraMap_eq_smul_one,map_sub,map_smul,hOne,smul_zero,sub_zero]
  let Nrm (t : Fin (m+1) → ℂ) :=
    finiteVolumeConnectedInteraction ((grassmannScalarPart d (Z t))⁻¹ • Z t)
  have hZ : AnalyticAt ℂ Z 0 := (F.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (hX 0))
  have hNorm := allWord_fieldNormalized_analyticAt Z 0 hZ hBase'
  have hNrm : AnalyticAt ℂ Nrm 0 := by
    exact allWord_connected_analyticAt_of_normalized _ _ hNorm
  have hMap (f : (Fin (m+1) → ℂ) → Algebra d) (hf : AnalyticAt ℂ f 0) :
      p (allWordLabelledJet 0 (m+1) v f) = iteratedFDeriv ℂ (m+1) (L ∘ f) 0 v := by
    change L (allWordNativeFieldTop (m+1) (allWordLabelledJet 0 (m+1) v f)) = _
    rw [allWordNativeFieldTop_apply,allWordLabelledJet_top_eq_iteratedFDeriv _ _ _ _ hf]
    exact (DFunLike.congr_fun (L.iteratedFDeriv_comp_left (i := m+1) (n := ⊤)
      hf.contDiffAt le_top) v).symm
  have hAct : HasSum (fun r => iteratedFDeriv ℂ (m+1) (coeffField r) 0 v)
      (iteratedFDeriv ℂ (m+1) read 0 v) := by
    have hm := hActivity.map p.toLinearMap.toAddMonoidHom p.continuous
    change HasSum (fun r => p (allWordLabelledJet 0 (m+1) v
      (fun t => vacuumPlanarSpatial_positivePart d (c r t))))
      (p (allWordLabelledJet 0 (m+1) v Nrm)) at hm
    rw [hMap Nrm hNrm] at hm
    refine hm.congr_fun (fun r => ?_)
    let positive t := vacuumPlanarSpatial_positivePart d (c r t)
    have hA : AnalyticAt ℂ positive 0 :=
      ((vacuumPlanarSpatial_positivePart d).toContinuousLinearMap.analyticAt _).comp
        (vacuumPlanarSpatial_logOrder_analyticAt F (hX 0) (r+1))
    have he : coeffField r = L ∘ positive := funext fun t => (hPos (c r t)).symm
    exact (congrArg (fun f => iteratedFDeriv ℂ (m+1) f 0 v) he).trans (hMap positive hA).symm
  refine hAct.congr_fun (fun r => congrArg
    (fun G : (Fin (m+1) → ℂ) → ℂ => iteratedFDeriv ℂ (m+1) G 0 v) (funext ?_))
  intro t
  unfold field coeffField
  rw [hSeries]

end TiltedIsing.Impl.RG.Packet3

