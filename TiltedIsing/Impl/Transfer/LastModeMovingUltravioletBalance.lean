-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletGridWords
public import TiltedIsing.Impl.Transfer.WitnessEqualDegree
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments

/-! # Charge balance of the actual moving ultraviolet coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- At each Taylor order, the actual zero-source moving log contains
only monomials with equal black and white degree. This holds for
every character because colour scaling commutes with the moving
moment functional for any fast matrix (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletLogCoefficient_colourBalanced
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (r : ℕ) :
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let V := witnessSpatialInteraction D β ξ hT cut y c out
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    SpatialKernelColourBalanced out (firstSourceOrdinaryLogCoefficient moment r) := by
  intro C V moment
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let Φ := ExteriorAlgebra.map (torusTotalColourMap n out 2)
  let Ψ := ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out 2))
  have hV : Φ V = V := by
    dsimp only [Φ, V]
    unfold witnessSpatialInteraction
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ =>
      torusPhysicalSiteInput_colourInvariant cut y _ _ out 2 two_ne_zero _ _
  have hmoment : PowerSeries.map Ψ.toRingHom moment = moment := by
    change PowerSeries.map Ψ.toRingHom
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) V) = _
    rw [firstSourceExternalMomentSeries_map]
    unfold moment firstSourceExternalMomentSeries
    congr 1
    funext k
    change ((k.factorial : ℂ)⁻¹) • Ψ (externalCovarianceFunctional C (V ^ k)) = _
    rw [← torusExternalCovarianceFunctional_colourMap C out 2 two_ne_zero,
      show ExteriorAlgebra.map (torusTotalColourMap n out 2) (V ^ k) = V ^ k by
        change Φ (V ^ k) = _
        rw [map_pow, hV]]
  apply spatialKernelColourBalanced_of_fixed out
  change Ψ (firstSourceOrdinaryLogCoefficient moment r) = _
  rw [firstSourceOrdinaryLogCoefficient_map, hmoment]

end TiltedIsing.Impl.Transfer
