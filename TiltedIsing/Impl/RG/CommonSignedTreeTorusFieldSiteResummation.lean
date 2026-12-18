-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterComparison
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion

/-! # Resummation of the physical retained site orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

private theorem centeredConnected_eq_of_exp {n : ℕ} (Z A : Algebra n)
    (hA : GrassmannEven A) (hExp : NormedSpace.exp A = Z) :
    let aug := grassmannScalarPart n
    aug Z = Complex.exp (aug A) ∧
      finiteVolumeConnectedInteraction ((aug Z)⁻¹ • Z) = A - aug A • 1 := by
  intro aug
  let W := A - aug A • 1
  have hW := outerLog_centered_isNilpotent A hA
  have hsplit : A = aug A • 1 + W := by unfold W; abel
  have hcomm : Commute (aug A • 1) W := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hscalar : NormedSpace.exp (aug A • 1 : Algebra n) =
      algebraMap ℂ (Algebra n) (Complex.exp (aug A)) := by
    rw [← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Algebra n) (aug A)).symm
  have hadd : NormedSpace.exp (aug A • 1 + W) =
      NormedSpace.exp (aug A • 1) * NormedSpace.exp W := by
    letI rationalAlgebra : NormedAlgebra ℚ (Algebra n) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_add_of_commute hcomm
  have hZ : Z = Complex.exp (aug A) • IsNilpotent.exp W := by
    rw [← hExp]
    conv_lhs => rw [hsplit]
    rw [hadd, hscalar, finiteVolume_exp_eq_nilpotent_exp W hW,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have haug : aug (IsNilpotent.exp W) = 1 := by
    unfold aug
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp W) = _
    rw [IsNilpotent.map_exp hW, isNilpotent_iff_eq_zero.mp (hW.map ExteriorAlgebra.algebraMapInv),
      IsNilpotent.exp_zero]
  have hz : aug Z = Complex.exp (aug A) := by rw [hZ, map_smul, haug, smul_eq_mul, mul_one]
  refine ⟨hz, ?_⟩
  rw [hz, hZ, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
  exact finiteVolumeConnectedInteraction_nilpotentExp W hW

private theorem siteOrder_even {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (V : Algebra n) (hV : GrassmannEven V) (k : ℕ) :
    let F := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod L)).toLinearMap
    GrassmannEven (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F V) k) := by
  intro F
  rw [grassmannEven_iff_parityMap]
  apply firstSourceOrdinaryLogCoefficient_momentSeries_fixed
  intro l
  change parityMap (GeneratorSpace m) (externalCovarianceFunctional C
    (ExteriorAlgebra.map (LinearMap.id.prod L) (V ^ l))) =
    externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod L) (V ^ l))
  apply (grassmannEven_iff_parityMap _).mp
  apply externalCovarianceFunctional_even
  have h : (parityMap (GeneratorSpace n × GeneratorSpace m)).comp
      (ExteriorAlgebra.map (LinearMap.id.prod L)) =
      (ExteriorAlgebra.map (LinearMap.id.prod L)).comp (parityMap (GeneratorSpace n)) := by
    simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.id_comp, LinearMap.comp_id]
  rw [show parityMap _ (ExteriorAlgebra.map (LinearMap.id.prod L) (V ^ l)) =
    ExteriorAlgebra.map (LinearMap.id.prod L) (parityMap _ (V ^ l)) from
      AlgHom.congr_fun h _,
    map_pow, (grassmannEven_iff_parityMap _).mp hV]

private theorem bareSiteInsertion_even
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) :
    GrassmannEven (physicalTorusUVBareSiteInsertion F β ξ hT cut y J A) := by
  rw [grassmannEven_iff_parityMap, physicalTorusUVBareSiteInsertion, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [map_smul, map_list_prod, List.map_map]
  have hm (q : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
      parityMap _ (ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)) =
        -(ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)) := by
    simp only [parityMap, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
  simp only [Function.comp_def, hm]
  let word := torusFirstTreesPatternWord (torusFirstTreesInputPattern p)
  let letter (q : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :=
    ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)
  have hprod : (word.map (fun q => -letter q)).prod = (word.map letter).prod := by
    have hmap : word.map (fun q => -letter q) = (word.map letter).map Neg.neg := by
      rw [List.map_map]
      rfl
    rw [hmap, List.prod_map_neg, List.length_map]
    have heven : Even word.length :=
      torusFirstTreesPatternWord_length_even (torusFirstTreesInputPattern p)
    rw [heven.neg_one_pow, one_mul]
  rw [hprod]

private theorem siteConnected_eq_orders_of_summable {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (V : Algebra n) (hV : GrassmannEven V) :
    let N : Algebra n →L[ℂ] Algebra m := ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod L)).toLinearMap
      ).toContinuousLinearMap
    let order := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries N.toLinearMap V)
    let A := ∑' k, order k
    let aug := grassmannScalarPart m
    let Y := finiteVolumeShellMoment C LinearMap.id L (NormedSpace.exp V)
    Summable (fun k => ‖order k‖) →
    aug Y = Complex.exp (aug A) ∧
      finiteVolumeConnectedInteraction ((aug Y)⁻¹ • Y) = A - aug A • 1 := by
  intro N order A aug Y hs
  have hN : N 1 = 1 := by
    change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod L) 1) = _
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  have hExp : NormedSpace.exp A = Y :=
    @firstSourceFunctional_exp_log_of_summable (Algebra n) (Algebra m)
      (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
      (FirstSourceGaussianBanach.externalComplete n) (FirstSourceGaussianBanach.externalRing m)
      (FirstSourceGaussianBanach.externalOne m) (FirstSourceGaussianBanach.externalAlgebra m)
      (FirstSourceGaussianBanach.externalComplete m) N hN V hs
  let P := (parityMap (GeneratorSpace m)).toLinearMap
  have hP k : P (order k) = order k :=
    (grassmannEven_iff_parityMap _).mp (siteOrder_even C L V hV k)
  have hA : GrassmannEven A := by
    rw [grassmannEven_iff_parityMap]
    exact ((hs.of_norm.hasSum.map P P.continuous_of_finiteDimensional).congr_fun
      (fun k => (hP k).symm)).unique hs.of_norm.hasSum
  exact centeredConnected_eq_of_exp Y A hA hExp

/-- At either absorbed cutoff the convergent connected orders recover
the physical site vacuum and the entire vacuum-normalized retained
interaction. This uses the original site Gaussian and the reciprocal
retained map in every coefficient. -/
theorem physicalTorusUVAbsorbedSiteField_connected_eq_orders_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (j : Fin 2) :
    let order := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j
    let Y := physicalTorusUVAbsorbedSiteField F β ξ hT G S O cut r out X j
    let A := ∑' k, order k
    let aug := grassmannScalarPart G.modes
    Summable (fun k => ‖order k‖) →
    aug Y = Complex.exp (aug A) ∧
      finiteVolumeConnectedInteraction ((aug Y)⁻¹ • Y) = A - aug A • 1 := by
  intro order Y A aug hs
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J (torusFirstStepProjectSources T E X)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
  let L := physicalTorusUVRetainedSiteMap G S O cut r out j
  have hV : GrassmannEven V := bareSiteInsertion_even F β ξ hT cut G.twist J _
  exact siteConnected_eq_orders_of_summable C L V hV hs

end TiltedIsing.Impl.RG.Packet3

