-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingStoppingOrder
import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization

/-! # The deleted Gaussian factor on the moving cutoff array -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- The moving first-step normalization and the dressed Gaussian eigenvalues
of its discarded slow modes combine to the physical deleted determinant
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The selected indices are in the unit
plateau, so the identity holds at singular twists as well. -/
theorem lastMode_movingFreeFactor_eq_deletedDeterminant_of_plateau
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (iPlus iMinus : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let P := sourceFastSetup F z
    let p i := torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
    let mode i := rgFourierProjection (p i)
    let χ := witnessMovingModeCutoff T y P
    χ iPlus = 1 → χ iMinus = 1 →
    firstStepConvolutionNormalization (P.mu ∘ p) χ *
        (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ {iPlus, iMinus},
          physicalDressedDispersion P (p i) / (χ i : ℂ)) =
      deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgDressedFourierDispersion P) (mode iPlus) (mode iMinus) := by
  classical
  intro P p mode χ hp hm
  have hmode : Function.Injective mode :=
    (lastMode_actualMomentum_injective T y).comp
      (torusFirstStepCharacterModeIndex T).symm.injective
  have hgrid : Finset.univ.image mode =
      rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y _
    · intro hx
      obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y x hx
      refine Finset.mem_image.mpr ⟨torusFirstStepCharacterModeIndex T η, Finset.mem_univ _, ?_⟩
      simpa only [mode, p, Equiv.symm_apply_apply, rgFourierProjection] using hη
  have hret (i) (hi : i ∈ ({iPlus, iMinus} : Finset _)) : χ i = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp
    · exact hm
  have hprofile (q : ℝ × ℝ) : 0 ≤ P.chi q :=
    (dressedDispersionSourceData_cutoff_bounds F.source q).1
  have hfast (i) (hi : χ i = 0) :
      (P.mu ∘ p) i = (physicalDressedDispersion P ∘ p) i :=
    (physicalDressedDispersion_eq_mu_of_cutoff_zero_of_nonneg P hprofile (p i) hi).symm
  have hcut (i) : χ i ∈ Set.Icc (0 : ℝ) 1 := witnessMovingCutoff_mem_Icc F z (p i)
  change _ * (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ {iPlus, iMinus},
    (physicalDressedDispersion P ∘ p) i / (χ i : ℂ)) = _
  rw [lastMode_fastNormalization_mul_deletedSlowProduct _ _ χ {iPlus, iMinus} hcut hret hfast]
  have hpair : ({iPlus, iMinus} : Finset _).image mode = {mode iPlus, mode iMinus} := by simp
  rw [deletedDeterminant, ← hgrid, ← hpair, ← Finset.image_sdiff _ _ hmode,
    Finset.prod_image (fun _ _ _ _ h => hmode h)]
  apply Finset.prod_congr rfl
  intro i _
  exact (rgDressedFourierDispersion_projection P (p i)).symm

end TiltedIsing.Impl.Transfer
