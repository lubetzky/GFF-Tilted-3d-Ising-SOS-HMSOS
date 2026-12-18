-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalSelectedReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import TiltedIsing.Impl.RG.CriticalFlowMatchingShell

/-! # The bare matching shell with the selected fields retained -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge

/-- Split the actual discarded outer covariance at the bare matching
shell on the shifted grid. This moves the initial polynomial into the
same causal grid prefix while preserving the two selected fields
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.selectedMoment_eq_bareMatchingShell
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hplateau : ∀ j ≤ 1, ∀ ν, adaptedInfraredCutoff M.infrared j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2) (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let P := M.infrared
    let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let G j := Matrix.diagonal fun i =>
      if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P j (q i) : ℂ) /
        localDispersion P.shell (grid i).1 (q i) else 0
    let C := finiteVolumeBBFGridCovariance Γ τ grid
      (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
    finiteVolumeShellMoment (G 0) LinearMap.id ψ X =
      finiteVolumeShellMoment (G 1) LinearMap.id ψ
        (finiteVolumeShellMoment C LinearMap.id LinearMap.id X) := by
  classical
  intro Γ P τ e q G C
  have hcov : G 0 = C + G 1 := by
    dsimp only [G, C, finiteVolumeBBFGridCovariance]
    rw [Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    let f := localDispersion P.shell (grid i).1 (q i)
    rw [criticalMatchingShell_halfCutoff]
    change (if i ∈ Finset.univ.image e then _ / f else 0) =
      (adaptedInfraredShellCutoff P 0 (q i) : ℂ) / f +
        (if i ∈ Finset.univ.image e then _ / f else 0)
    by_cases hi : i ∈ Finset.univ.image e
    · rw [ite_eq_left hi, ite_eq_left hi, ← add_div, adaptedInfraredShellCutoff, Complex.ofReal_sub,
        sub_add_cancel]
    · have ha : grid i ∉ Set.range (S.discardedGridEmbedding ω) := by
        intro h
        obtain ⟨j, hj⟩ := h
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, grid.symm_apply_eq.mpr hj⟩)
      have hz := S.shellCutoff_eq_zero_off_discardedGrid M ω hP hχ hActive hplateau
        (grid i) ha 0 (by decide)
      change adaptedInfraredShellCutoff P 0 (q i) = 0 at hz
      simp [hi, hz]
  rw [hcov, lastMode_selectedMoment_add_covariance]

end TiltedIsing.Impl.Transfer
