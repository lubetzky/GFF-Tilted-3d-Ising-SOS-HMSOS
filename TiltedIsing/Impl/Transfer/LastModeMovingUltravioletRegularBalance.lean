-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBalance
public import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion

/-! # Charge balance before summing the regular torus logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The actual moving torus cumulant is colour balanced for each ordered
tuple of ordinary pattern inputs. In particular a restriction to regular
tuples preserves the equal-degree condition before taking its Taylor
series (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingUltraviolet_tuple_colourBalanced
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (P : Fin (m + 1) → RGTorusPattern T) :
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X j := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (P j) •
      witnessPatternInput cut y r out (P j)
    SpatialKernelColourBalanced out (gaussianCovarianceJointCumulant C X) := by
  intro C X
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let φ := torusTotalColourMap n out 2
  let ψ := gaussianDiagonalScale (torusOutColourWeights out 2)
  have hX (j : Fin (m + 1)) : ExteriorAlgebra.map φ (X j) = X j := by
    change ExteriorAlgebra.map φ (witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (P j) •
      witnessPatternInput cut y r out (P j)) = _
    rw [map_smul]
    apply congrArg (witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (P j) • ·)
    exact torusPhysicalSiteInput_colourInvariant cut y _ _ out 2 two_ne_zero (P j) 1
  have h := gaussianCovarianceJointCumulant_map_of_functional C φ ψ
    (torusExternalCovarianceFunctional_colourMap C out 2 two_ne_zero) X
  apply spatialKernelColourBalanced_of_fixed out
  rw [← h]
  exact congrArg (gaussianCovarianceJointCumulant C) (funext hX)

end TiltedIsing.Impl.Transfer
