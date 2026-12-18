-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOldCover

/-! # Exact dot and wall slices of original outer and vertical owners -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem indexedFaceSlice_eq_of_indices {α β : Type} [DecidableEq β]
    (index : α → β) (reference footprint : Set α) (I : Finset β)
    (hI : footprint = {q ∈ reference | index q ∈ I}) (i : β) :
    {q ∈ footprint | index q = i} =
      if i ∈ I then {q ∈ reference | index q = i} else ∅ := by
  rw [hI]
  ext q
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]
    change (q ∈ reference ∧ index q ∈ I) ∧ index q = i ↔
      q ∈ reference ∧ index q = i
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hi⟩, h.2⟩⟩
  · rw [ite_eq_right hi]
    change (q ∈ reference ∧ index q ∈ I) ∧ index q = i ↔ False
    exact ⟨fun h => hi (h.2 ▸ h.1.2), False.elim⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- Each original outer incidence is empty outside the collar indices. In
the collar its actual slice is exactly the lifted dot or the complete wall
row at that quotient slot (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_outerIncidence_eq_rows (d : CylHistoryOuterDefect X.history.lower) :
    let P' := cylRot 0 Pₛ
    let σ := axisRotatedConfig 0 ref
    ∃ I : Finset (CylAxisSquareTorus P' 2 × Fin 3),
      (I.card : ℝ) ≤ 38 * cylHistoryDefectExcess X.history.lower (Sum.inl d) ∧
      ∀ (x : Square) (j : Fin 3) (q : CylOrientedFace P'),
        (q ∈ cylRotOrbitEquiv Pₛ 0 '' auxiliaryOldOwnerFaces X (.inl (.inl d)) ∧
            cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j)) ↔
          (QuotientAddGroup.mk x, j) ∈ I ∧
            ((j = 2 ∧ q = cylOrientedFace P'
              (((x.1, x.2, TiltedIsing.columnHeight σ x - 1), 2), true)) ∨
            ∃ w : Fin 2, j = verticalWallNormal w ∧
              ∃ k < (verticalWallRow σ x w).length,
                q = cylOrientedFace P'
                  (((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k), j), true)) := by
  intro P' σ
  obtain ⟨I, hI, hfaces⟩ := auxiliaryHistory_outerFootprint_indices_energy X d
  refine ⟨I, hI, fun x j q => ?_⟩
  let i : CylAxisSquareTorus P' 2 × Fin 3 := (QuotientAddGroup.mk x, j)
  have h := Set.ext_iff.mp (indexedFaceSlice_eq_of_indices cylVerticalFaceIndex _ _ I hfaces i) q
  have hr := auxiliaryHistory_outerFaceIndex_eq_row_or_dot X d x j q
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi] at h
    exact h.trans ((and_iff_right hi).symm.trans (and_congr_right fun _ => hr))
  · rw [ite_eq_right hi] at h
    exact h.trans (iff_of_false (Set.notMem_empty _) (fun hp => hi hp.1))

/-- Each original vertical incidence is empty outside the collar indices. In
the collar its actual slice is exactly the lifted dot or the complete wall
row at that quotient slot (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_verticalIncidence_eq_rows (d : ↥X.history.verticalDefects) :
    ∃ I : Finset (CylAxisSquareTorus Pₛ 2 × Fin 3),
      (I.card : ℝ) ≤ 38 * auxiliaryOldOwnerExcess X (.inr d) ∧
      ∀ (x : Square) (j : Fin 3) (q : CylOrientedFace Pₛ),
        (q ∈ auxiliaryOldOwnerFaces X (.inr d) ∧
            cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j)) ↔
          (QuotientAddGroup.mk x, j) ∈ I ∧
            ((j = 2 ∧ q = cylOrientedFace Pₛ
              (((x.1, x.2, TiltedIsing.columnHeight ref x - 1), 2), true)) ∨
            ∃ w : Fin 2, j = verticalWallNormal w ∧
              ∃ k < (verticalWallRow ref x w).length,
                q = cylOrientedFace Pₛ
                  (((x.1, x.2, TiltedIsing.columnHeight ref x - 1 - k), j), true)) := by
  obtain ⟨I, hI, hfaces⟩ := auxiliaryHistory_verticalFootprint_indices_energy X d
  refine ⟨I, hI, fun x j q => ?_⟩
  let i : CylAxisSquareTorus Pₛ 2 × Fin 3 := (QuotientAddGroup.mk x, j)
  have h := Set.ext_iff.mp (indexedFaceSlice_eq_of_indices cylVerticalFaceIndex _ _ I hfaces i) q
  have hr := auxiliaryHistory_verticalFaceIndex_eq_row_or_dot X d x j q
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi] at h
    exact h.trans ((and_iff_right hi).symm.trans (and_congr_right fun _ => hr))
  · rw [ite_eq_right hi] at h
    exact h.trans (iff_of_false (Set.notMem_empty _) (fun hp => hi hp.1))

end
end TiltedIsing.Impl.Interface
