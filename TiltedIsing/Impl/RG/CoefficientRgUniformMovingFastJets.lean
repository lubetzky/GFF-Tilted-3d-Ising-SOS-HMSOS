-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMovingCutoff
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledJets

import Mathlib.Tactic

/-! # Common coordinate jets of the physical fast multiplier -/

public section

namespace TiltedIsing.Impl.RG

/-- A common cutoff Gevrey pair and a common bare plateau give one pair of coordinate-jet
bounds of the actual moving multiplier on all the compact-weight charts
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingFastCovariance_uniformJets_of_plateau_and_cutoff
    {ι : Type*} {W : CoefficientRgCompactLiquidWeightSet} {w : ι → LiquidHoneycombWeights}
    {F : ι → DressedDispersionSourceFastFamily} {r : ℝ}
    (h : CoefficientRgFastPlateauUniformInputs W w F r)
    (hcut : UniformGevreyTwoFamily
      ((i : ι) × DressedSourceParameter (F i).s₀.val (F i).bStar) ℂ
      (fun p k => (physicalDispersionCutoff (sourceFastSetup (F p.1) p.2) k : ℂ))) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
      ∀ k ∈ physicalMomentumFundamentalSquare, ∀ a b,
        ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (F i) y)) (a, b) k‖ ≤
          A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, hlower⟩ := coefficientRgKasteleynSymbol_boundedBelow_uniform W h.radius_pos
  obtain ⟨C, Bn, hC, hBn, hsm, hbound⟩ := hcut
  obtain ⟨M, G, hM, hG, hjets⟩ := coefficientRgMovingFastCovariance_jets_of_clearance
  refine ⟨(1 + C) * δ⁻¹, 2 * max Bn (4 * G * (1 + δ⁻¹ * M)), by positivity, by positivity, ?_⟩
  exact hjets h hδ hC hBn
    (fun i k hk => hlower _ (h.weight_mem i) k
      (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk))
    (fun i y => hsm ⟨i, y⟩) (fun i y => hbound ⟨i, y⟩)

end TiltedIsing.Impl.RG
