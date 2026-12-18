-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Fully contracted choices in the signed ultraviolet coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- Only the fully contracted fast choice contributes to the vacuum
coordinate of the exact signed BBF expansion. This filters the same
finite carrier that occurs in the moving root term, with no change
to its signs or contraction histories (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_bbfCoordinateSum_eq_fullChoice
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)
    (hbal : firstTreeRoleCount (firstTreeChoiceRole colour Finset.univ) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour Finset.univ) .fastBlack) :
    let role := firstTreeChoiceRole colour Finset.univ
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role hbal)
    let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role hbal) (w ∘ firstTreeRoleWhiteSlot role hbal)
    let external := e ∘ firstTreeRoleExternalSlot role hbal
    torusFirstStepBBFCoordinateSum C a colour b w e ∅ =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ k ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
          ∑ label, torusFirstStepBBFCoordinateSummand f C' external ∅ S k label := by
  intro role f C' external
  unfold torusFirstStepBBFCoordinateSum
  rw [Finset.sum_eq_single ⟨Finset.univ, hbal⟩]
  · intro P _ hP
    have ht : firstTreeRoleCount (firstTreeChoiceRole colour P.val) .external ≠ 0 := by
      have hP' : P.val ≠ Finset.univ := fun he => hP (Subtype.ext he)
      obtain ⟨j, hj⟩ : ∃ j, j ∉ P.val := by
        by_contra! h
        exact hP' (Finset.eq_univ_of_forall h)
      apply Nat.ne_of_gt
      exact Fintype.card_pos_iff.mpr ⟨⟨j, by simp [firstTreeChoiceRole, hj]⟩⟩
    dsimp only
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro label _
    unfold torusFirstStepBBFCoordinateSummand
    rw [Reference.coord_ιMulti_eq_zero_of_card_ne _ (by simpa only [Finset.card_empty] using Ne.symm ht),
      mul_zero]
  · simp

end TiltedIsing.Impl.Transfer
