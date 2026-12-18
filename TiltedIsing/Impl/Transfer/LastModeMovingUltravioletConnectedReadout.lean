-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartSeries
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # The summed ultraviolet chart on the actual shifted grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The readout of the summed ultraviolet chart is the image of the
actual connected logarithm with its vacuum removed. This is the
ultraviolet contribution to the input of the bare matching shell
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletGridReadout_eq_connectedLog_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ)
    (terms : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let log := S.ultravioletSiteLog β ξ hT cut c out
    (∀ U, Summable (fun r => ‖(monomialBasis d).coord U (log r)‖)) →
    (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (∑' r, terms r) =
      ∑' r, ExteriorAlgebra.map φ (log (r + 1) - grassmannScalarPart d (log (r + 1)) • 1)) →
    let W := ∑' r, log r
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (∑' r, terms r) =
      ExteriorAlgebra.map φ (W - grassmannScalarPart d W • 1) := by
  intro Γ τ φ log hlog hread W
  let R : Algebra d →L[ℂ] Algebra m :=
    ((ExteriorAlgebra.map φ).toLinearMap.comp
      (LinearMap.id - (grassmannScalarPart d).smulRight (1 : Algebra d))).toContinuousLinearMap
  have hR (v : Algebra d) : R v = ExteriorAlgebra.map φ (v - grassmannScalarPart d v • 1) :=
    rfl
  have hzero : log 0 = 0 := by
    simp [log, LastModeMovingCoordinates.ultravioletSiteLog, firstSourceOrdinaryLogCoefficient]
  have hsum : Summable log := (firstSourceExternal_norm_summable_of_coordinates _ hlog).of_norm
  have hsumR : Summable (fun r => R (log r)) := (R.hasSum hsum.hasSum).summable
  have hshift : (∑' r, R (log (r + 1))) = ∑' r, R (log r) := by
    simpa only [Finset.sum_range_one, hzero, map_zero, zero_add, Nat.add_comm] using
      hsumR.sum_add_tsum_nat_add 1
  exact hread.trans ((tsum_congr fun r => (hR (log (r + 1))).symm).trans
    (hshift.trans ((R.map_tsum hsum).symm.trans (hR W))))

end TiltedIsing.Impl.Transfer
