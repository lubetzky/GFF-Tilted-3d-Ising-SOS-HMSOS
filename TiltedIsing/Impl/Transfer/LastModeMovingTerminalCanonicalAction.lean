-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAction

/-! # Terminal action estimate in the selected coordinates of the causal prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The norm estimate for the terminal chart uses the fixed selected map
of the causal prefix, even though its proof enumerates only the
discarded modes whose terminal covariance is nonzero
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalTerminalCanonicalAction_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily)
    (H lo hi ρ : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hρ : 0 < ρ) :
    ∃ ε η C : ℝ, 0 < ε ∧ 0 < η ∧ 0 < C ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale M.infrared.shell (S.J + 1)
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (M.infrared.shell.p ν)) = 1) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ j ≤ S.J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (κ : ℝ), 0 ≤ κ →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
      let Z := M.bulk.referenceNormalization S.J
      let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let e₀ := (S.discardedGridEmbedding ω).trans grid.symm.toEmbedding
      let G (i : Fin d) := if i ∈ Finset.univ.image e₀ then
        let x := finiteVolumeBBFGridMomentum Γ τ (grid i)
        let l := linearDispersion M.infrared.shell (grid i).1 x
        let r := localDispersion M.infrared.shell (grid i).1 x - l
        (Z : ℂ) * ((adaptedInfraredCutoff M.infrared (S.J + 1) x : ℂ) / ((Z : ℂ) * l + r))
        else 0
      ‖U‖ < η →
      let X := finiteVolumeBBFGridChartPolynomial Γ M.infrared.shell.p τ grid κ ρ s U
      let Q := finiteVolumeShellMoment (Matrix.diagonal G) LinearMap.id
        ((Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction selected)
        (NormedSpace.exp X)
      grassmannScalarPart 2 Q ≠ 0 ∧
        ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Q)⁻¹ • Q)‖ ≤ C * ‖U‖ := by
  obtain ⟨ε, η, C, hε, hη, hC, h⟩ :=
    lastMode_causalTerminalSelectedAction_le_of_matchedFamily F H lo hi ρ hH hlo hhi hρ
  refine ⟨ε, η, C, hε, hη, hC, ?_⟩
  intro a β δ w Dk M hM T y S hshape s hs₁ hs₂ hplateau hnear hratio ω d grid κ hκ
    Γ τ U hU Z selected e₀ G hsmall X Q
  have hread := h a M hM S hshape hs₁ hs₂ hplateau hnear hratio ω grid κ hκ U hU hsmall
  have hsel {m : ℕ} (e : Fin m ↪ Fin S.discarded) :
      ((S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding) ∘ Fin.natAdd m = selected := by
    funext ν
    change grid.symm (S.terminalGridEmbedding ω e (Fin.natAdd m ν)) =
      grid.symm (S.terminalGridEmbedding ω (Function.Embedding.refl _) (Fin.natAdd S.discarded ν))
    rw [S.terminalGridEmbedding_natAdd, S.terminalGridEmbedding_natAdd]
  dsimp only at hread
  simpa only [hsel] using hread

end TiltedIsing.Impl.Transfer
