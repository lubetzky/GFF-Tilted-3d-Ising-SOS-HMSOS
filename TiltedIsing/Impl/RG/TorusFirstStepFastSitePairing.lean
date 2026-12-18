-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
public import TiltedIsing.Impl.RG.TorusFirstTreesReducedNodeFourierCoefficients
import TiltedIsing.Impl.RG.FirstIntegrationExternalCutoff
import Mathlib.Tactic

/-! # Actual fast pairing in site coordinates

The normalized black transform and the unnormalized white dual
transform give one reciprocal volume factor per contracted pair.
This identifies the spatial fast covariance of the original
Grassmann generator pair (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The mode covariance pulled back to the original black and white
site generators is the periodized physical fast kernel, with the
common unitary gauge of the white generator kept explicit. -/
theorem torusFirstStep_actualFastSitePairing_eq
    {T : RGTorusShape} (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (b w : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let black := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y)
        (blackVector (torusFirstStepBlackModeIndex T b)))).1
    let white := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y)
        (whiteVector (torusFirstStepWhiteModeIndex T w)))).2
    (∑ i, black i * torusFirstTreesActualFastModeCovariance D y i i * white i) =
      torusFirstStepModeGauge y * torusFirstStepActualFastQuotientValue D y (w - b) := by
  intro n black white
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let I := torusFirstStepCharacterModeIndex T
  have hn : Fintype.card Q = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hB (η : AddChar Q ℂ) : black (I η) = (n : ℂ)⁻¹ * η b := by
    dsimp only [I, black]
    rw [torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient]
    unfold torusFirstTreesSpatialFourierCoefficient torusFirstTreesBlackOccurrenceSpatialKernel
    change ((Fintype.card Q : ℂ)⁻¹ * ∑ z : Q,
      η z * if torusFirstStepBlackModeIndex T z = torusFirstStepBlackModeIndex T b
        then 1 else 0) = _
    rw [hn]
    congr 1
    calc
      _ = ∑ z : Q, if z = b then η z else 0 := by simp [mul_ite]
      _ = _ := Fintype.sum_ite_eq' b (fun z => η z)
  have hW (η : AddChar Q ℂ) :
      white (I η) = torusFirstStepModeGauge y * η (-w) := by
    dsimp only [I, white]
    rw [torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient,
      torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
    unfold torusFirstTreesWhiteOccurrenceSpatialKernel
    simp [mul_ite]
  have hb (i : Fin n) : black i = (n : ℂ)⁻¹ * I.symm i b := by
    simpa only [I.apply_symm_apply] using hB (I.symm i)
  have hw (i : Fin n) : white i = torusFirstStepModeGauge y * I.symm i (-w) := by
    simpa only [I.apply_symm_apply] using hW (I.symm i)
  unfold torusFirstStepActualFastQuotientValue
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, hw, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- The external cutoff acts as the identity on the actual retained
modes, including singular modes with a zero quadratic coefficient. -/
theorem torusFirstStep_externalPlateau_of_separation {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hslow : 0 < torusFirstStepActualModeCutoff D.cutoff y η) :
    firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun
      (2 * D.cutoff.d.1) (torusFirstStepActualModeMomentum y η) = 1 := by
  let k := torusFirstStepActualModeMomentum y η
  have hchi : (D.cutoff.chi k : ℂ) ≠ 0 := by
    exact_mod_cast hslow.ne'
  apply mul_right_cancel₀ hchi
  rw [one_mul]
  exact firstIntegrationExternalCutoffSymbol_mul_chi D.cutoff D.profile.plateau
    D.profile.support hsep k

end TiltedIsing.Impl.RG
