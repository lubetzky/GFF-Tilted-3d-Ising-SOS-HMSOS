-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNativeScalarActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityFromScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # The summed positive native activity on the finite spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann PowerSeries
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance fieldNativeActivityRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldNativeActivitySMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem fieldNativeActivity_rawExp_even
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) :
    GrassmannEven (NormedSpace.exp (vacuumPlanarSpatial_rawPolynomial V cut ix U)) := by
  let X := vacuumPlanarSpatial_rawPolynomial V cut ix U
  have hX : GrassmannEven X := by
    unfold X vacuumPlanarSpatial_rawPolynomial
    apply grassmannEven_sum
    intro a _
    apply GrassmannEven.smul
    rw [← List.ofFn_comp', ← ExteriorAlgebra.ιMulti_apply]
    apply grassmannEven_of_mem_exteriorPower
    · exact (Finset.mem_filter.mp a.1.property).2.2
    · exact ExteriorAlgebra.ιMulti_range ℂ _ ⟨_,rfl⟩
  let P := parityMap (GeneratorSpace m)
  have hP : Continuous P := P.toLinearMap.continuous_of_finiteDimensional
  let fieldNativeRationalAlgebra : NormedAlgebra ℚ (Algebra m) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [grassmannEven_iff_parityMap]
  change P (NormedSpace.exp X) = NormedSpace.exp X
  have h := NormedSpace.map_exp P hP X
  change P (NormedSpace.exp X) = NormedSpace.exp (P X) at h
  exact h.trans (congrArg NormedSpace.exp ((grassmannEven_iff_parityMap X).mp hX))

private theorem fieldNativeActivity_scalarLogCoeff
    {m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra m) (r : ℕ) :
    let E := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id emit
    grassmannScalarPart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap X) r) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X) r := by
  intro E
  rw [grassmannScalarPart_eq_augmentation]
  change ExteriorAlgebra.algebraMapInv (firstSourceOrdinaryLogCoefficient _ r) = _
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  apply congrArg (fun L => firstSourceOrdinaryLogCoefficient L r)
  apply PowerSeries.ext
  intro j
  simp only [firstSourceExternalMomentSeries, coeff_mk]
  apply congrArg (((j.factorial : ℂ)⁻¹) • ·)
  rw [← AlgHom.toLinearMap_apply, ← grassmannScalarPart_eq_augmentation]
  change grassmannScalarPart d (finiteVolumeShellMoment C LinearMap.id emit (X^j)) = _
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- Absolute mass in the four native scalar slots evaluates the full
positive field activity on the same finite shell, with its surviving
generator map kept throughout. -/
theorem vacuumPlanarSpatial_nativeFieldActivity_hasSum_of_rowMass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m d : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (e b : CoefficientRgEdge) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let E := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id emit
    let X t := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)
    let c (r : ℕ) t := vacuumPlanarSpatial_positivePart d
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1))
    let Z t := E (NormedSpace.exp (X t))
    let UV := vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀)
    (∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt), n > 2*cut → UV w n a x = 0) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [e] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [b] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [e,b] i‖) →
    grassmannScalarPart d (Z x₀) ≠ 0 ∧
    HasSum (fun r => vacuumPlanarSpatial_labelledJet (c r) x₀ (direction e) (direction b))
      (vacuumPlanarSpatial_labelledJet
        (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart d (Z t))⁻¹ • Z t))
        x₀ (direction e) (direction b))
    := by
  intro C E X c Z UV hCut hEmpty hLeft hRight hBoth
  let N := (grassmannEvenPositiveSupports m).card+1
  have hN (t : A) : X t ^ N = 0 := vacuumPlanarSpatial_rawPolynomial_pow_eq_zero V (2*cut) ix (f t)
  have hX := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f x₀ hf
  have hVacuum := vacuumPlanarSpatial_nativeVacuum_hasSum_of_rowMass g V cut ix e b f x₀ direction hf
    N hN hCut hEmpty hLeft hRight hBoth
  have hBase : grassmannScalarPart d (Z x₀) ≠ 0 := by
    change grassmannScalarPart d (finiteVolumeShellMoment C LinearMap.id emit (NormedSpace.exp (X x₀))) ≠ 0
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
    exact hVacuum.1
  let log (r : ℕ) (t : A) :=
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (X t)) (r+1)
  let F := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
  let L (r : ℕ) (t : A) := grassmannScalarPart m
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F (X t)) (r+1))
  have hScalarEq (r : ℕ) (t : A) : L r t = grassmannScalarPart d (log r t) :=
    (vacuumPlanarSpatial_nativeLogCoeff_eq_scalarFunctional C (X t) (r+1)).trans
      (fieldNativeActivity_scalarLogCoeff C emit (X t) (r+1)).symm
  have hScalarRaw := vacuumPlanarSpatial_nativeScalarJet_norm_summable_of_rowMass
    g V cut ix e b f x₀ direction hf hCut hEmpty hLeft hRight hBoth
  have hScalar : Summable (fun r => ‖vacuumPlanarSpatial_labelledJet
      (fun t => grassmannScalarPart d (log r t)) x₀ (direction e) (direction b)‖) :=
    hScalarRaw.congr (fun r => congrArg norm (congrArg
      (fun a => vacuumPlanarSpatial_labelledJet a x₀ (direction e) (direction b))
      (funext (hScalarEq r))))
  have hField := vacuumPlanarSpatial_labelledFieldActivity_norm_summable_of_scalarActivity
    E (vacuumPlanarSpatial_shellMomentLinear_one C _ _) X x₀ (direction e) (direction b) hX hScalar
  have hEven (t : A) : GrassmannEven (Z t) := shellMoment_even C LinearMap.id emit
    (fieldNativeActivity_rawExp_even V (2*cut) ix (f t))
  exact ⟨hBase, vacuumPlanarSpatial_fieldActivity_hasSum E
    (vacuumPlanarSpatial_shellMomentLinear_one C _ _) X x₀ (direction e) (direction b) hX
    N hN hBase (Eventually.of_forall hEven) hField⟩

end TiltedIsing.Impl.RG.Packet3

