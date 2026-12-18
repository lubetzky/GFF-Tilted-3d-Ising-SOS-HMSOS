-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # Parity of the actual compensated ultraviolet seed -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.46 [`prop:witness-first-integration`]. The ordinary first-step
exponential, including the compensating quadratic, has even
Grassmann degree on the sampled grid. The finite chart substitution
and the ordinary fast covariance may be chosen before taking the
summable logarithm. -/
theorem LastModeMovingCoordinates.ultravioletGridSeed_even_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {n d : ℕ} (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (φ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (jet : Fin d → ℂ)
    (hsum : ∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (S.ultravioletSiteLog β ξ hT cut c out j)‖)) :
    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut c out j
    let C₀ := grassmannScalarPart n W
    GrassmannEven (NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal jet))) := by
  intro W C₀
  let V := witnessSpatialInteraction F β ξ hT cut y c out
  let cov := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional cov) V
  let π := parityMap (GeneratorSpace n)
  have hV : parityMap _ V = V := by
    unfold V witnessSpatialInteraction
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      torusFirstTreesPhysicalSiteInput_parity cut y _ _ out _ _
  have hmoment : moment.map π.toRingHom = moment := by
    ext j
    simp only [moment, firstSourceExternalMomentSeries, PowerSeries.coeff_map,
      PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
    rw [← externalCovarianceFunctional_parityMap, map_pow, hV]
  have hlog (j : ℕ) : π (S.ultravioletSiteLog β ξ hT cut c out j) =
      S.ultravioletSiteLog β ξ hT cut c out j := by
    change π (firstSourceOrdinaryLogCoefficient moment j) =
      firstSourceOrdinaryLogCoefficient moment j
    rw [firstSourceOrdinaryLogCoefficient_map, hmoment]
  have hW : π W = W := by
    have hn := firstSourceExternal_norm_summable_of_coordinates _ hsum
    let L := π.toLinearMap.toContinuousLinearMap
    change L (∑' j, S.ultravioletSiteLog β ξ hT cut c out j) = _
    rw [L.map_tsum hn.of_norm]
    exact tsum_congr hlog
  let U := ExteriorAlgebra.map φ (W - C₀ • 1) + bilinearForm d (Matrix.diagonal jet)
  let π' := parityMap (GeneratorSpace d)
  have hU : π' U = U := by
    dsimp only [U, π']
    rw [map_add, parityMap_exteriorMap, map_sub, map_smul, map_one]
    change ExteriorAlgebra.map φ (π W - C₀ • 1) +
      parityMap (GeneratorSpace d) (bilinearForm d (Matrix.diagonal jet)) = _
    rw [hW, (grassmannEven_iff_parityMap _).mp (bilinearForm_even _)]
  rw [grassmannEven_iff_parityMap]
  change π' (NormedSpace.exp U) = _
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) π'
    π'.toLinearMap.continuous_of_finiteDimensional U
    (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top U 0), hU]

end TiltedIsing.Impl.Transfer
