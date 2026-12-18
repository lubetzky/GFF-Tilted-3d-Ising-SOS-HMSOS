-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldActivityMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNativeActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent

/-! # The native field moment at every finite labelled source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance allWordNativeFieldRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordNativeFieldSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- On the original finite native Gaussian section, scalar activity mass
in all labelled subwords pays the full signed connected field activity. -/
theorem allWord_nativeFieldActivity_hasSum_of_subwordMass
    {n d : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin n ≃ JetLeg × V)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (m : ℕ) (U : SourceWord → Raw) (w labels : Fin (m+1) → CoefficientRgEdge)
    (h : Function.Injective labels) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hf : f ∘ labels = w)
    (hCut : ∀ u n (a : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → U u n a x = 0)
    (hMass : ∀ mask, let e := List.ofFn (allWordSubword (m+1) mask w)
      Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e i‖)) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let X (t : Fin (m+1) → ℂ) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (allWordRawGerm U w t)
    let F := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id emit
    let Z t := F (NormedSpace.exp (X t))
    let c (r : ℕ) t := vacuumPlanarSpatial_positivePart d
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1))
    let v := allWordCoordinateDirection (m+1)
    grassmannScalarPart d (Z 0) ≠ 0 ∧
      HasSum (fun r => allWordLabelledJet 0 (m+1) v (c r))
        (allWordLabelledJet 0 (m+1) v
          (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart d (Z t))⁻¹ • Z t))) := by
  intro C X F Z c v
  have hGerm := allWordRawGerm_analyticAt U w (0 : Fin (m+1) → ℂ)
  have hX : AnalyticAt ℂ X 0 := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix _ _ hGerm
  have hScalar := allWord_nativeVacuumSignedReadout_hasSum_of_subwordMass
    g V cut ix m U w labels h f hf hCut hMass
  have hF : F 1 = 1 := vacuumPlanarSpatial_shellMomentLinear_one C _ _
  have hBase : grassmannScalarPart d (Z 0) ≠ 0 := by
    change grassmannScalarPart d (finiteVolumeShellMoment C LinearMap.id emit (NormedSpace.exp (X 0))) ≠ 0
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
    exact hScalar.1
  let L (r : ℕ) t := firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1)
  have hL (r : ℕ) t : grassmannScalarPart d (L r t) =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (X t)) (r+1) :=
    fieldNativeActivity_scalarLogCoeff C emit (X t) (r+1)
  have hAbs := allWord_fieldActivity_norm_summable_of_scalarActivity F hF X 0 (m+1) v hX
    (hScalar.2.2.congr fun r => congrArg norm (congrArg (allWordLabelledJet 0 (m+1) v) (funext (hL r)).symm))
  let N := (grassmannEvenPositiveSupports n).card+1
  have hN t : X t ^ N = 0 :=
    vacuumPlanarSpatial_rawPolynomial_pow_eq_zero V (2*cut) ix (allWordRawGerm U w t)
  have hEven t : GrassmannEven (Z t) := shellMoment_even C LinearMap.id emit
    (fieldNativeActivity_rawExp_even V (2*cut) ix (allWordRawGerm U w t))
  exact ⟨hBase,allWord_fieldActivity_hasSum_of_mass F hF X 0 (m+1) v hX N hN
    hBase (Eventually.of_forall hEven) hAbs⟩

end TiltedIsing.Impl.RG.Packet3

