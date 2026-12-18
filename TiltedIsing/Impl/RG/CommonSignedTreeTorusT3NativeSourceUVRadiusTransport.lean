-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

private theorem sourceSpatialInput_changeRadius
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (r t : ℝ) (ht : t ≠ 0) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset (RGTorusEdgeOrbit T)) (X : RGTorusEdgeOrbit T → ℂ) :
    let f := gaussianDiagonalScale (n := d) (fun _ => ((r / t : ℝ) : ℂ))
    lastModeSampledSourceSpatialInput F β ξ hT cut y r out E X =
      ExteriorAlgebra.map (firstTreeExternalGeneratorMap f)
        (lastModeSampledSourceSpatialInput F β ξ hT cut y t out E X) := by
  intro f
  let a := Real.sqrt cut.cutoff.d.val
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hrt : (r : ℂ) / (t : ℂ) * (t : ℂ) = (r : ℂ) := div_mul_cancel₀ _ htc
  have hv (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
      firstTreeExternalGeneratorMap f (torusFirstTreesPhysicalSiteVector T cut y (t/a) (t*a) out p) =
        torusFirstTreesPhysicalSiteVector T cut y (r/a) (r*a) out p := by
    unfold torusFirstTreesPhysicalSiteVector
    by_cases hp : p.2 = 0
    · simp only [hp, ite_true, firstTreeExternalGeneratorMap, LinearMap.prodMap_apply,
        LinearMap.id_apply]
      congr 1
      funext j
      cases hj : (out j).2 <;>
        simp only [f, gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, hj,
          Bool.false_eq_true, ite_false, ite_true, mul_zero, Complex.ofReal_div]
      rw [← mul_assoc, mul_neg, ← mul_div_assoc, hrt]
    · simp only [hp, ite_false, firstTreeExternalGeneratorMap, LinearMap.prodMap_apply,
        LinearMap.id_apply]
      congr 1
      funext j
      cases hj : (out j).2 <;>
        simp only [f, gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, hj,
          Bool.true_eq_false, ite_false, ite_true, mul_zero, Complex.ofReal_mul]
      rw [Complex.ofReal_div, ← mul_assoc, ← mul_assoc, hrt]
  unfold lastModeSampledSourceSpatialInput
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold torusFirstTreesPhysicalSiteInput
  rw [map_smul, map_list_prod]
  simp only [List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι, ← hv, a]

private theorem sourceSpatialGridMap_comp_radius
    {T : RGTorusShape} {d m : ℕ} (y : Fin 3 → ℂ)
    (r t a : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) :
    (lastModeSpatialGridMap y (r/a) (r*a) out grid p).comp
      (gaussianDiagonalScale (n := d) (fun _ => ((r/t : ℝ) : ℂ))) =
      lastModeSpatialGridMap y (t/a) (t*a) out grid p := by
  apply LinearMap.ext
  intro v
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb : (r : ℂ) / t * ((r : ℂ) / a)⁻¹ = ((t : ℂ) / a)⁻¹ := by
    rw [inv_div, inv_div]
    field_simp
  have hw : (r : ℂ) / t * ((r : ℂ) * a)⁻¹ = ((t : ℂ) * a)⁻¹ := by
    field_simp
  change lastModeSpatialGridMap y (r/a) (r*a) out grid p (((r/t : ℝ) : ℂ) • v) = _
  rw [map_smul]
  unfold lastModeSpatialGridMap
  simp only [LinearMap.comp_apply]
  rw [← map_smul]
  congr 1
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.smul_mk, smul_smul, Complex.ofReal_div, Complex.ofReal_mul]
  have black (k l : ℂ) : (r : ℂ) / t * (k * (l * ((r : ℂ) / a)⁻¹)) =
      k * (l * ((t : ℂ) / a)⁻¹) := by
    rw [mul_left_comm, mul_left_comm ((r : ℂ) / t), hb]
  have white (k l M : ℂ) : (r : ℂ) / t * (k * (l * (M * ((r : ℂ) * a)⁻¹))) =
      k * (l * (M * ((t : ℂ) * a)⁻¹)) := by
    rw [mul_left_comm, mul_left_comm ((r : ℂ) / t), mul_left_comm ((r : ℂ) / t), hw]
  rw [black, white]

/-- The auxiliary spatial radius cancels in the compensated polynomial at
every nonzero choice, since the grid map restores both external field units. -/
theorem physicalTorusCompensatedUVPolynomial_eq_of_nonzero_radius
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X =
      physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut t out E X := by
  classical
  let A := physicalNativeShellChart (movingNativeChart O)
  let a := Real.sqrt cut.cutoff.d.val
  let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let Y := torusFirstStepProjectSources T E X
  let V (u : ℝ) := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist u out marks Y
  let g (u : ℝ) := lastModeSpatialGridMap G.twist (u/a) (u*a) out G.grid A.shell.p
  let f := gaussianDiagonalScale (n := d) (fun _ => ((r/t : ℝ) : ℂ))
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  let L (u : ℝ) := (G.projection O 0).comp ((firstBulkDualGeneratorMap G.modes).comp (g u))
  let J := GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d
  let Jring : NormedRing J := FirstSourceGaussianBanach.jointRing _ _
  let Jalg : NormedAlgebra ℂ J := FirstSourceGaussianBanach.jointAlgebra _ _
  let Jtop : IsTopologicalRing J := @NonUnitalSeminormedRing.toIsTopologicalRing J inferInstance
  let Jadd : IsTopologicalAddGroup J := @IsTopologicalRing.isTopologicalAddGroup J _ _ Jtop
  let Jbound : IsBoundedSMul ℂ J := IsBoundedSMul.of_norm_smul_le Jalg.norm_smul_le
  let Jsmul : ContinuousSMul ℂ J := IsBoundedSMul.continuousSMul
  let Jrat : NormedAlgebra ℚ J := NormedAlgebra.restrictScalars ℚ ℂ J
  let exp (U : J) := @NormedSpace.exp _ _ _ Jtop U
  let M : J →ₐ[ℂ] J := ExteriorAlgebra.map (firstTreeExternalGeneratorMap f)
  have hV : V r = M (V t) := sourceSpatialInput_changeRadius F β ξ hT cut G.twist r t ht out marks Y
  have hMap : M (exp (V t)) = exp (M (V t)) :=
    NormedSpace.map_exp M M.toLinearMap.continuous_of_finiteDimensional (V t)
  have hExp : exp (V r) = M (exp (V t)) := (congrArg exp hV).trans hMap.symm
  have hGrid : (g r).comp f = g t := sourceSpatialGridMap_comp_radius G.twist r t a hr ht
    (Real.sqrt_ne_zero'.mpr cut.cutoff.d.property) out G.grid A.shell.p
  have hL : (L r).comp f = L t := by
    simp only [L, LinearMap.comp_assoc, hGrid]
  have hRead : ExteriorAlgebra.map (L r) (externalCovarianceFunctional C (exp (V r))) =
      ExteriorAlgebra.map (L t) (externalCovarianceFunctional C (exp (V t))) := by
    rw [hExp]
    change ExteriorAlgebra.map (L r) (externalCovarianceFunctional C
      (ExteriorAlgebra.map (LinearMap.id.prodMap f) (exp (V t)))) = _
    rw [externalCovarianceFunctional_map_prodMap, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hL]
  unfold physicalTorusCompensatedUVPolynomial
  exact congrArg (fun P => finiteVolumeShellMoment _ LinearMap.id (G.projection A 0)
    (P * ExteriorAlgebra.map (G.projection O 0) (bilinearExp G.modes _))) hRead

end TiltedIsing.Impl.RG.Packet3
