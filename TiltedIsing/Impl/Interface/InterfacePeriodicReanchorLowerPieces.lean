-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicHistoryReanchor
public import TiltedIsing.Impl.Interface.InterfaceAtomCover
import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationLocality

/-! # Lower stack-cover pieces under diagonal reanchoring -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The selected lower pieces of a periodic component agree literally
after diagonal reanchoring. The projected incidence and reference image
determine the canonical selector through its specification. -/
theorem lowerPieces_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (K : ℤ) (C : (historyOverlapGraph h).ConnectedComponent) :
    lowerPieces (sosMixedTranslateHistory K h) (sosMixedTranslateHistoryComponentEquiv K h C) =
      lowerPieces h C := by
  ext p
  simp only [lowerPieces, Finset.mem_image, Finset.mem_univ, true_and]
  exact Set.ext_iff.mp (sosMixedTranslateComponentPieces_range_eq K h C).symm p

/-- Reanchoring an actual isolated atom keeps all its lower rows and dots. -/
theorem atomLowerPieces_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    atomLowerPieces (z.diagonalTranslate K) = atomLowerPieces z := by
  ext p
  simp only [atomLowerPieces, Finset.mem_biUnion, Finset.mem_univ, true_and]
  change (∃ D, p ∈ lowerPieces (sosMixedTranslateHistory K z.history.lower) D) ↔
    ∃ C, p ∈ lowerPieces z.history.lower C
  let e := sosMixedTranslateHistoryComponentEquiv K z.history.lower
  constructor
  · rintro ⟨D, hp⟩
    obtain ⟨C, rfl⟩ := e.surjective D
    rw [lowerPieces_diagonalTranslate] at hp
    exact ⟨C, hp⟩
  · rintro ⟨C, hp⟩
    exact ⟨e C, (lowerPieces_diagonalTranslate z.history.lower K C).symm ▸ hp⟩

end
end TiltedIsing.Impl.Interface
