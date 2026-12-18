-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMovingFastJets
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledRows

import Mathlib.Tactic

/-! # Common weighted spatial rows on the actual moving charts -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff BigOperators

/-- One positive weighted summable row majorizes ordinary and restricted neighbor
contractions on all the selected moving charts (the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingFastRows_of_plateau_and_cutoff
    {ι : Type*} {W : CoefficientRgCompactLiquidWeightSet} {w : ι → LiquidHoneycombWeights}
    {F : ι → DressedDispersionSourceFastFamily} {r : ℝ}
    (h : CoefficientRgFastPlateauUniformInputs W w F r)
    (hcut : UniformGevreyTwoFamily
      ((i : ι) × DressedSourceParameter (F i).s₀.val (F i).bStar) ℂ
      (fun p k => (physicalDispersionCutoff (sourceFastSetup (F p.1) p.2) k : ℂ))) :
    ∃ (a G : ℝ) (k : ℤ × ℤ → ℝ), 0 < a ∧ 0 < G ∧
      (∀ x, 0 ≤ k x) ∧
      Summable (fun x => firstIntegrationTreeSpatialWeight a x * k x) ∧
      (∑' x, firstIntegrationTreeSpatialWeight a x * k x) ≤ G ∧
      ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, ‖dressedSourceFastSpatialMatrixElement (F i) y x‖ ≤ k x) ∧
        (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
          ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement (F i) y
            (fatPatternSymbolNeighbor x r)‖ ≤ k x) := by
  obtain ⟨A, B, hA, hB, hjet⟩ := coefficientRgMovingFastCovariance_uniformJets_of_plateau_and_cutoff h hcut
  let b := (Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * B)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨G, k, hG, hnn, hsum, hmass, hrow⟩ := coefficientRgMovingFastRows_of_decay F hA hb
    (fun i => movingFastCovariance_decay_of_coordinateJets (F i) hA hB (hjet i))
  exact ⟨b / 2, G, k, half_pos hb, hG, hnn, hsum, hmass, hrow⟩

end TiltedIsing.Impl.RG
