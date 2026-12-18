-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteRadius
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # Change of ultraviolet external radius at finite source -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Each sourced logarithm coefficient scales by its exterior degree
when the common field radius changes (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.sourceLog_coordinate_changeRadius
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (r t : ℝ) (ht : t ≠ 0)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) :
    let X u := lastModeSampledSourceSpatialInput D β ξ hT cut y u out F A
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log u := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X u))
    ∀ (U : Finset (Fin (2 * d))) (j : ℕ), (monomialBasis d).coord U (log r j) =
      ((r / t : ℝ) : ℂ) ^ U.card * (monomialBasis d).coord U (log t j) := by
  intro X C log U j
  let f := gaussianDiagonalScale (n := d) (fun _ => ((r / t : ℝ) : ℂ))
  let L := ExteriorAlgebra.map f
  have hX : X r = ExteriorAlgebra.map (firstTreeExternalGeneratorMap f) (X t) := by
    unfold X lastModeSampledSourceSpatialInput
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => ultravioletSiteInput_changeRadius cut y r t ht out _ _)
  have he (j : ℕ) : log r j = L (log t j) := by
    change firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X r)) j =
      L (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X t)) j)
    rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
    congr 1
    ext m
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, hX, ← map_pow]
    exact congrArg (((m.factorial : ℂ)⁻¹) • ·)
      (LinearMap.congr_fun (firstTreeExternalFunctional_naturality C f) (X t ^ m))
  rw [he, show L = ExteriorAlgebra.map f from rfl, initialEndpoint_diagonal_coordinate]
  exact congrArg (fun z : ℂ => z * _) (Finset.prod_const _)

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence on each finite output coordinate is invariant
under the common exterior field change (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sourceLog_summable_of_radius
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (r t : ℝ) (ht : t ≠ 0)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) :
    let X u := lastModeSampledSourceSpatialInput D β ξ hT cut y u out F A
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log u := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X u))
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log t j)‖)) →
    ∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log r j)‖) := by
  intro X C log hlog U
  have he (j : ℕ) : (monomialBasis d).coord U (log r j) =
      ((r / t : ℝ) : ℂ) ^ U.card * (monomialBasis d).coord U (log t j) :=
    S.sourceLog_coordinate_changeRadius β ξ hT cut r t ht out F A U j
  simp_rw [he, norm_mul]
  exact (hlog U).mul_left _

set_option backward.isDefEq.respectTransparency false in
/-- A norm bound at one exterior radius transfers to all coordinates
of bounded degree at the frame radius. The volume-independent source
charge is preserved by this field change (eq. (5.41) [`eq:finite-mixed-source-kernel`]). -/
theorem LastModeMovingCoordinates.sourceLog_increment_mass_le_of_radius
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (r t : ℝ)
    (ht : 0 < t) (htr : t ≤ r)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) (b : ℕ) :
    let X v a := lastModeSampledSourceSpatialInput D β ξ hT cut y v out F a
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log v a := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X v a))
    ((∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log t A j)‖)) ∧
      (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log t 0 j)‖))) →
    let W v a := ∑' j, log v a j
    ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).filter (fun U => U.card ≤ b),
      ENNReal.ofReal ‖(monomialBasis d).coord U (W r A - W r 0)‖ ≤
      ENNReal.ofReal ((r / t) ^ b) *
        ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord U (W t A - W t 0)‖ := by
  intro X C log h W
  have hrt : 1 ≤ r / t := (le_div_iff₀ ht).2 (by simpa using htr)
  have hcoord (a : RGTorusEdgeOrbit T → ℂ)
      (ha : ∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log t a j)‖))
      (U : Finset (Fin (2 * d))) :
      (monomialBasis d).coord U (W r a) =
        ((r / t : ℝ) : ℂ) ^ U.card * (monomialBasis d).coord U (W t a) := by
    let π := ((monomialBasis d).coord U).toContinuousLinearMap
    have ht' := (firstSourceExternal_norm_summable_of_coordinates _ ha).of_norm
    have hr' := (firstSourceExternal_norm_summable_of_coordinates _
      (S.sourceLog_summable_of_radius β ξ hT cut r t ht.ne' out F a ha)).of_norm
    change π (∑' j, log r a j) = _ * π (∑' j, log t a j)
    rw [π.map_tsum hr', π.map_tsum ht', ← tsum_mul_left]
    exact tsum_congr (S.sourceLog_coordinate_changeRadius β ξ hT cut r t ht.ne' out F a U)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  · intro U hU
    rw [map_sub, hcoord A h.1 U, hcoord 0 h.2 U, ← mul_sub, ← map_sub]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hrt),
      ENNReal.ofReal_mul (by positivity)]
    have hU' := (Finset.mem_filter.mp hU).2
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hrt hU')) bot_le

end TiltedIsing.Impl.Transfer
