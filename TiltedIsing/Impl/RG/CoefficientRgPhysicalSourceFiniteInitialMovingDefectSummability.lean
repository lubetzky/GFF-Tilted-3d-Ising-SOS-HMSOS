-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingAnalytic
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSaturatedDerivative
import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputTail
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRestriction

/-! # Absolute summability of the signed finite-volume marked series -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- On the same retained chart used for the bulk limit, every individual
source derivative is absolutely summable over connected tuples. A positive
saturation radius pays for the derivative and the local phase has norm
one (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingWindowMarkedNorm_summable_of_reservedMass
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d e : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW s η ρ : ℝ)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hρ : 0 < ρ)
    (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (f : Fin (2*d) ↪o Fin (2*e)) (p : Fin (2*d) → HexVertex)
    (hf : (out : Fin (2*e) → _) ∘ f = quotientHex (rgPeriodLattice T.basis) ∘ p)
    (base : TorusFirstTreesInput T J → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (edge : RGTorusEdgeOrbit T)
    (U : Finset (Fin (2*d))) (hU : out.symm root ∈ U.image f)
    (hmass : torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ
      out base root ≠ ⊤) :
    Summable (fun i => ‖torusFirstTreesMovingMarkedTorusTerm w y fast slow rB rW p U base edge i‖) := by
  have H := torusFirstTrees_movingSaturatedCoordinate_summable_of_reservedMass w y fast slow rB rW
    s η ρ hs hη out base root (U.image f) hU hmass
  refine (H.mul_left ρ⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  have h := torusFirstTrees_movingSiteTuple_deriv_le_saturated w y fast slow rB rW out
    i.2 (fun j => base (i.2 j)) edge (U.image f) ρ hρ.le
  have h' := (le_inv_mul_iff₀ hρ).2 (by simpa only [mul_comm] using h)
  unfold torusFirstTreesMovingMarkedTorusTerm
  rw [← hf, torusFirstTrees_movingSiteTupleDerivative_restrict,
    ← mul_assoc (∏ j ∈ U, torusFirstTreesPlanarOutputSign j)]
  let phase := (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
    (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (p j))⁻¹
  change ‖phase * _ / ((i.1+1).factorial : ℂ)‖ ≤ ρ⁻¹ * ‖_ / ((i.1+1).factorial : ℂ)‖
  have hphase : ‖phase‖ = 1 := torusFirstTrees_localPhase_norm y p U
  simp only [norm_div, norm_mul, hphase, one_mul]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h' (norm_nonneg ((i.1+1).factorial : ℂ))

end TiltedIsing.Impl.RG
