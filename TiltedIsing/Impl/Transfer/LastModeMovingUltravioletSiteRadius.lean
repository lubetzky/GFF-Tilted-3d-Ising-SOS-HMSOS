-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionTreeBound
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # Changing the external radius of the moving ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

private theorem ultravioletSiteInput_changeRadius
    {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (r t : ℝ) (ht : t ≠ 0)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (z : ℂ) :
    let f := gaussianDiagonalScale (n := d) (fun _ => ((r / t : ℝ) : ℂ))
    torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
        (r * Real.sqrt cut.cutoff.d.1) out P z =
      ExteriorAlgebra.map (firstTreeExternalGeneratorMap f)
        (torusFirstTreesPhysicalSiteInput cut y (t / Real.sqrt cut.cutoff.d.1)
          (t * Real.sqrt cut.cutoff.d.1) out P z) := by
  intro f
  have hv (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
      firstTreeExternalGeneratorMap f (torusFirstTreesPhysicalSiteVector T cut y
        (t / Real.sqrt cut.cutoff.d.1) (t * Real.sqrt cut.cutoff.d.1) out p) =
      torusFirstTreesPhysicalSiteVector T cut y
        (r / Real.sqrt cut.cutoff.d.1) (r * Real.sqrt cut.cutoff.d.1) out p := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hrt : (r : ℂ) / (t : ℂ) * (t : ℂ) = (r : ℂ) := div_mul_cancel₀ _ ht'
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
          Bool.true_eq_false, ite_false, ite_true, mul_zero, Complex.ofReal_div, Complex.ofReal_mul]
      rw [← mul_assoc, ← mul_assoc, hrt]
  unfold torusFirstTreesPhysicalSiteInput
  rw [map_smul, map_list_prod]
  simp only [List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι, hv]

set_option backward.isDefEq.respectTransparency false in
/-- Changing the two external radii by a common factor multiplies every
site logarithm coefficient by that factor to its external degree. The
fast covariance and the scalar logarithm are independent of this
auxiliary radius (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSiteLog_coordinate_changeRadius
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r t : ℝ) (ht : t ≠ 0)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : ℕ) (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (S.ultravioletSiteLog β ξ hT cut r out j) =
      ((r / t : ℝ) : ℂ) ^ U.card *
        (monomialBasis d).coord U (S.ultravioletSiteLog β ξ hT cut t out j) := by
  let f := gaussianDiagonalScale (n := d) (fun _ => ((r / t : ℝ) : ℂ))
  let F := ExteriorAlgebra.map f
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let X u := witnessSpatialInteraction A β ξ hT cut y u out
  have hX : X r = ExteriorAlgebra.map (firstTreeExternalGeneratorMap f) (X t) := by
    unfold X witnessSpatialInteraction
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => ultravioletSiteInput_changeRadius cut y r t ht out _ _)
  have hlog : S.ultravioletSiteLog β ξ hT cut r out j =
      F (S.ultravioletSiteLog β ξ hT cut t out j) := by
    unfold LastModeMovingCoordinates.ultravioletSiteLog
    change firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X r)) j =
      F (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X t)) j)
    rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
    congr 1
    ext m
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, hX, ← map_pow]
    exact congrArg (((m.factorial : ℂ)⁻¹) • ·)
      (LinearMap.congr_fun (firstTreeExternalFunctional_naturality C f) (X t ^ m))
  rw [hlog, show F = ExteriorAlgebra.map f from rfl, initialEndpoint_diagonal_coordinate]
  exact congrArg (fun z : ℂ => z * _) (Finset.prod_const _)

set_option backward.isDefEq.respectTransparency false in
/-- The two absolute series needed for the moving ultraviolet comparison
can use any external radius once the actual first-step estimates supply
them at one nonzero radius. This applies to each fixed finite output
carrier, so the change of radius requires no uniform bound on its size
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.ultravioletSeries_summable_of_radius
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r t : ℝ) (ht : t ≠ 0)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hlog : ∀ U, Summable (fun j => ‖(monomialBasis d).coord U
      (S.ultravioletSiteLog β ξ hT cut t out j)‖))
    (htuple : WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y t out) :
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
      (S.ultravioletSiteLog β ξ hT cut r out j)‖)) ∧
      WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out := by
  constructor
  · intro U
    simpa only [S.ultravioletSiteLog_coordinate_changeRadius β ξ hT cut r t ht out, norm_mul]
      using (hlog U).mul_left ‖((r / t : ℝ) : ℂ) ^ U.card‖
  intro U
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let f := gaussianDiagonalScale (n := d) (fun _ => ((r / t : ℝ) : ℂ))
  let V u (i : FirstTreeInputTupleIndex (RGTorusPattern T)) v :=
    witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (i.2 v) •
      witnessPatternInput cut y u out (i.2 v)
  have hV (i : FirstTreeInputTupleIndex (RGTorusPattern T)) :
      V r i = fun v => ExteriorAlgebra.map (firstTreeExternalGeneratorMap f) (V t i v) := by
    funext v
    unfold V witnessPatternInput
    rw [ultravioletSiteInput_changeRadius cut y r t ht out, map_smul]
  have he (i : FirstTreeInputTupleIndex (RGTorusPattern T)) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (V r i)) =
        ((r / t : ℝ) : ℂ) ^ U.card *
          (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (V t i)) := by
    rw [hV i, firstTreeExternalCumulant_naturality, initialEndpoint_diagonal_coordinate]
    exact congrArg (fun z : ℂ => z * _) (Finset.prod_const _)
  change Summable (fun i => ‖(monomialBasis d).coord U
    (gaussianCovarianceJointCumulant C (V r i)) / ((i.1 + 1).factorial : ℂ)‖)
  simp_rw [he, mul_div_assoc, norm_mul]
  exact (htuple U).mul_left _

end TiltedIsing.Impl.Transfer
