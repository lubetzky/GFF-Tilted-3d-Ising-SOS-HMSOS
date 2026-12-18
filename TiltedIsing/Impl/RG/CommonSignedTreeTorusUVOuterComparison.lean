-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterVacuumMass
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.RG.GaussianPartialProjection
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Signed connected coefficients of the original outer UV integral -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- A labelled input of the physical outer site integral, including the
source factor and the signed patch word. -/
@[expose] noncomputable def physicalTorusOuterSiteInput
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) (p : TorusFirstTreesInput T J) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  let P := torusFirstTreesInputPattern p
  let coef := torusFirstTreesPatchInputSign P *
    (torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
      torusFirstTreesInputSourceFactor A p)
  coef • ((torusFirstTreesPatternWord P).map fun q =>
    ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)).prod

/-- The exact outgoing transform of an original site occurrence. The
reflected Fourier map, the signed dual and the outer projection act in
the same order as in the physical polynomial. -/
@[expose] noncomputable def physicalTorusOuterSiteMap {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes :=
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p
  ((G.projection O 0).comp ((firstBulkDualGeneratorMap G.modes).comp φ)).comp
    (physicalTorusUVSiteLift cut G.twist r out)

/-- The physical outer order is assembled from the original labelled
tuple, with the same signed body for the retained and vacuum
coordinates and exactly one connected factorial. -/
@[expose] noncomputable def physicalTorusOuterLogOrder
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (k : ℕ) :
    Algebra G.modes :=
  let L := physicalTorusOuterSiteMap G O cut r out
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let A := torusFirstStepProjectSources T E X
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  ∑ p : Fin k → TorusFirstTreesInput T J,
    ((k.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (LinearMap.id.prod L)
        (physicalTorusOuterSiteInput D β ξ hT cut G.twist A (p i)))

/-- The independent bare insertion gives the signed connected orders
in the full outer grid algebra. -/
theorem physicalTorusOuterLogOrder_eq_logCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (k : ℕ) :
    let L := physicalTorusOuterSiteMap G O cut r out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    let V := physicalTorusUVBareSiteInsertion D β ξ hT cut G.twist
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E X)
    physicalTorusOuterLogOrder D β ξ hT G S O cut r out X k =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) V) k := by
  intro L C V
  let M := ExteriorAlgebra.map (LinearMap.id.prod L)
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let A := torusFirstStepProjectSources T E X
  let Y (p : TorusFirstTreesInput T J) := physicalTorusOuterSiteInput D β ξ hT cut G.twist A p
  change (∑ p : Fin k → TorusFirstTreesInput T J, ((k.factorial : ℂ)⁻¹) •
    gaussianCovarianceJointCumulant C (fun i => M (Y (p i)))) = _
  rw [firstSourceGaussianTupleCumulant_log_coefficient (m := k) C (fun p => M (Y p))]
  have hV : (∑ p, M (Y p)) = M V := map_sum M Y Finset.univ |>.symm
  rw [hV]
  congr 1
  ext j
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_pow, M]

/-- The empty Fourier word of every actual outer order is exactly the
bare site vacuum order on the same source. The outgoing map drops
out through augmentation, with the connected factorial unchanged. -/
theorem physicalTorusOuterLogOrder_scalar
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (k : ℕ) :
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    let V := physicalTorusUVBareSiteInsertion D β ξ hT cut G.twist
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E X)
    grassmannScalarPart G.modes (physicalTorusOuterLogOrder D β ξ hT G S O cut r out X k) =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) V) k := by
  intro C V
  let L := physicalTorusOuterSiteMap G O cut r out
  let F := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap
  let a : Algebra G.modes →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  rw [physicalTorusOuterLogOrder_eq_logCoefficient, grassmannScalarPart_eq_augmentation]
  change a (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F V) k) = _
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext j
  simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  apply congrArg (((j.factorial : ℂ)⁻¹) • ·)
  have h := physicalTorusShellMoment_scalar C LinearMap.id L (V ^ j)
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply, grassmannScalarPart_eq_augmentation] at h
  exact h

noncomputable local instance outerComparisonRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance outerComparisonJointRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

noncomputable local instance outerComparisonContinuousSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

noncomputable local instance outerComparisonJointSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le).continuousSMul

private theorem outerExternalLog_parity {n d m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m)
    (V : GaussianExternalAlgebra n d) (hV : parityMap _ V = V) (k : ℕ) :
    let F := (ExteriorAlgebra.map P).toLinearMap.comp (externalCovarianceFunctional C)
    let f := firstSourceExternalMomentSeries F V
    parityMap (GeneratorSpace m) (firstSourceOrdinaryLogCoefficient f k) =
      firstSourceOrdinaryLogCoefficient f k := by
  intro F f
  let Q := parityMap (GeneratorSpace m)
  have hp (j : ℕ) : Q (F (V ^ j)) = F (V ^ j) := by
    change Q (ExteriorAlgebra.map P (externalCovarianceFunctional C (V ^ j))) =
      ExteriorAlgebra.map P (externalCovarianceFunctional C (V ^ j))
    exact (grassmannEven_iff_parityMap _).mp
      (grassmannEven_exteriorMap P (externalCovarianceFunctional_even C _ (by rw [map_pow, hV])))
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext j
  simp only [f, PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  exact congrArg (((j.factorial : ℂ)⁻¹) • ·) (hp j)

private theorem outerLog_centered_isNilpotent {n : ℕ} (L : Algebra n)
    (h : GrassmannEven L) :
    IsNilpotent (L - grassmannScalarPart n L • 1) := by
  apply grassmannEven_zeroScalar_isNilpotent
  · rw [grassmannEven_iff_parityMap, map_sub, map_smul, map_one, (grassmannEven_iff_parityMap _).mp h]
  · rw [map_sub, map_smul, referenceUV_scalarPart_one, smul_eq_mul, mul_one, sub_self]

/-- Once the full signed outer series is absolutely summable, its
augmentation and its centered part recover exactly the outer vacuum
and the incoming interaction used in the cutoff correction. -/
theorem physicalTorusOuterConnected_eq_logOrders_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) :
    let row := physicalTorusOuterLogOrder D β ξ hT G S O cut r out X
    let Z := physicalTorusOuterUVPolynomial D β ξ hT G S O cut r out E X
    let a := grassmannScalarPart G.modes
    let L := ∑' k, row k
    Summable (fun k => ‖row k‖) →
      a Z = Complex.exp (a L) ∧ finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z) = L - a L • 1 := by
  intro row Z a L hsum
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let A := torusFirstStepProjectSources T E X
  let Y := physicalTorusUVBareSiteInsertion D β ξ hT cut G.twist J A
  let V := lastModeSampledSourceSpatialInput D β ξ hT cut G.twist r out J A
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p
  let P := (G.projection O 0).comp ((firstBulkDualGeneratorMap G.modes).comp φ)
  let M := ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusUVSiteLift cut G.twist r out))
  let F : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d →L[ℂ]
      Algebra G.modes :=
    ((ExteriorAlgebra.map P).toLinearMap.comp (externalCovarianceFunctional C)).toContinuousLinearMap
  have hY : M Y = V := physicalTorusUVBareSiteInsertion_map D β ξ hT cut G.twist r out J A
  have hcoeff k : row k = firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap V) k := by
    rw [show row k = _ from physicalTorusOuterLogOrder_eq_logCoefficient D β ξ hT G S O cut r out X k]
    congr 1
    ext j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, F, LinearMap.coe_toContinuousLinearMap, ← hY, ← map_pow]
    have hM :
        ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusOuterSiteMap G O cut r out)) =
          (ExteriorAlgebra.map (LinearMap.id.prodMap P)).comp M := by
      rw [ExteriorAlgebra.map_comp_map]
      rfl
    rw [hM, AlgHom.comp_apply]
    exact congrArg (((j.factorial : ℂ)⁻¹) • ·)
      (LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C P) (M (Y ^ j)))
  have hF : F 1 = 1 := by
    change ExteriorAlgebra.map P (externalCovarianceFunctional C 1) = 1
    simp [← externalCovarianceFunctional_doubled]
  have hExp : NormedSpace.exp L = Z := by
    unfold L
    simp_rw [hcoeff]
    let s := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    exact @firstSourceFunctional_exp_log_of_summable (GaussianExternalAlgebra s d) (Algebra G.modes)
      (FirstSourceGaussianBanach.jointRing s d) (FirstSourceGaussianBanach.jointAlgebra s d)
      (FirstSourceGaussianBanach.jointComplete s d) (FirstSourceGaussianBanach.externalRing G.modes)
      (FirstSourceGaussianBanach.externalOne G.modes) (FirstSourceGaussianBanach.externalAlgebra G.modes)
      (FirstSourceGaussianBanach.externalComplete G.modes) F hF V (hsum.congr fun k => congrArg norm (hcoeff k))
  let Q := parityMap (GeneratorSpace G.modes)
  have hV : parityMap _ V = V := by
    unfold V lastModeSampledSourceSpatialInput
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => torusFirstTreesPhysicalSiteInput_parity _ _ _ _ _ _ _)
  have hrowEven k : Q (row k) = row k := by
    rw [hcoeff]
    exact outerExternalLog_parity C P V hV k
  have hLEven : GrassmannEven L := by
    rw [grassmannEven_iff_parityMap]
    change Q L = L
    exact ((hsum.of_norm.hasSum.map Q Q.toLinearMap.continuous_of_finiteDimensional).congr_fun
      (fun k => (hrowEven k).symm)).unique hsum.of_norm.hasSum
  let W := L - a L • 1
  have hW : IsNilpotent W := outerLog_centered_isNilpotent _ hLEven
  have hL : L = a L • 1 + W := by unfold W; abel
  have hcomm : Commute (a L • 1) W := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hsExp : NormedSpace.exp (a L • 1 : Algebra G.modes) =
      algebraMap ℂ (Algebra G.modes) (Complex.exp (a L)) := by
    rw [← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Algebra G.modes) (a L)).symm
  letI outerComparisonRat : NormedAlgebra ℚ (Algebra G.modes) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hAdd : NormedSpace.exp (a L • 1 + W) =
      NormedSpace.exp (a L • 1) * NormedSpace.exp W := NormedSpace.exp_add_of_commute hcomm
  have hEx : NormedSpace.exp W = IsNilpotent.exp W := finiteVolume_exp_eq_nilpotent_exp W hW
  rw [hL, hAdd, hsExp, hEx, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hExp
  have hwScalar : a (IsNilpotent.exp W) = 1 := by
    change grassmannScalarPart G.modes (IsNilpotent.exp W) = 1
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp W) = _
    rw [IsNilpotent.map_exp hW]
    have hp : IsNilpotent ((ExteriorAlgebra.algebraMapInv : Algebra G.modes →ₐ[ℂ] ℂ) W) :=
      hW.map (ExteriorAlgebra.algebraMapInv : Algebra G.modes →ₐ[ℂ] ℂ)
    rw [isNilpotent_iff_eq_zero.mp hp, IsNilpotent.exp_zero]
  have hz : a Z = Complex.exp (a L) := by
    rw [← hExp, map_smul, hwScalar, smul_eq_mul, mul_one]
  refine ⟨hz, ?_⟩
  rw [hz, ← hExp, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
  exact finiteVolumeConnectedInteraction_nilpotentExp W hW

/-- Insert the signed outer winding orders into the incoming endpoint
of the physical cutoff correction. The two sides use the same
projected compensated outer chart. The vacuum is the product of the
two scalar factors from those orders. -/
theorem physicalTorusOuter_sub_sampled_eq_of_signedOrders
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (V : JetKernel O.shell.p) (U : SourceWord → Raw)
    (plane winding : ℕ → Algebra G.modes) :
    let F : GridModes G.modes := { physicalKernelGrid G (movingNativeChart O) with chart := O }
    let B := ExteriorAlgebra.map (G.projection O 0) (F.bulk 0 V + F.sourceValue 2 0 E X U)
    let Z := physicalTorusOuterUVPolynomial D β ξ hT G S O cut r out E X
    let a := grassmannScalarPart G.modes
    let center := fun W : Algebra G.modes => W - a W • 1
    let c := physicalTorusOuterLogOrder D β ξ hT G S O cut r out X
    Summable (fun k => ‖plane k‖) → Summable (fun k => ‖winding k‖) →
    (∀ k, c k = plane k + winding k) →
    center (∑' k, plane k) + physicalTorusOuterUVCompensatingForm G S O = B →
      (finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z) +
        physicalTorusOuterUVCompensatingForm G S O) - B = center (∑' k, winding k) ∧
      a Z = Complex.exp (a (∑' k, plane k)) * Complex.exp (a (∑' k, winding k)) := by
  intro F B Z a center c hp hw hrow hsample
  have hc : Summable (fun k => ‖c k‖) := (hp.add hw).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => by rw [hrow]; exact norm_add_le _ _)
  have hsum : (∑' k, c k) = (∑' k, plane k) + ∑' k, winding k :=
    (tsum_congr hrow).trans (hp.of_norm.tsum_add hw.of_norm)
  obtain ⟨hz, hV⟩ := physicalTorusOuterConnected_eq_logOrders_of_summable
    D β ξ hT G S O cut r out X hc
  change a Z = Complex.exp (a (∑' k, c k)) at hz
  change finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z) = center (∑' k, c k) at hV
  have hcenter (V W : Algebra G.modes) : center (V + W) = center V + center W := by
    unfold center
    rw [map_add, add_smul]
    abel
  constructor
  · rw [hV, hsum, hcenter, ← hsample]
    abel
  · rw [hz, hsum, map_add, Complex.exp_add]

end TiltedIsing.Impl.RG.Packet3

