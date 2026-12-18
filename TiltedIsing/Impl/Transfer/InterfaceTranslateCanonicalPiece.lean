-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.PeriodicWitness

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Select a singleton when possible, otherwise the first admissible row direction. -/
def canonicalProjectedPiece (n a b : ℕ+) (S : Finset (PeriodicTile n a b))
    (valid : StraightRow → Prop) (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J) : StackCoverPiece :=
  if hs : ∃ e, S = projectedPieceTiles n a b (.inl e) then
    .inl (Classical.choose hs)
  else if h0 : ∃ J, S = projectedPieceTiles n a b (.inr J) ∧ valid J ∧ J.direction = 0 then
    .inr (Classical.choose h0)
  else .inr (Classical.choose (show ∃ J : StraightRow,
      S = projectedPieceTiles n a b (.inr J) ∧ valid J from by
    obtain ⟨P, hP, hv⟩ := h
    cases P with
    | inl e => exact False.elim (hs ⟨e, hP⟩)
    | inr J => exact ⟨J, hP, hv J rfl⟩))

/-- The canonical selection preserves the projected set and row validity. -/
theorem canonicalProjectedPiece_spec (n a b : ℕ+) (S : Finset (PeriodicTile n a b))
    (valid : StraightRow → Prop) (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J) :
    S = projectedPieceTiles n a b (canonicalProjectedPiece n a b S valid h) ∧
      ∀ J, canonicalProjectedPiece n a b S valid h = .inr J → valid J := by
  unfold canonicalProjectedPiece
  split
  · rename_i hs
    refine ⟨Classical.choose_spec hs, ?_⟩
    intro J hJ
    cases hJ
  · split
    · rename_i hs h0
      refine ⟨(Classical.choose_spec h0).1, ?_⟩
      intro J hJ
      cases hJ
      exact (Classical.choose_spec h0).2.1
    · rename_i hs h0
      have hex : ∃ J : StraightRow, S = projectedPieceTiles n a b (.inr J) ∧ valid J := by
        obtain ⟨P, hP, hv⟩ := h
        cases P with
        | inl e => exact False.elim (hs ⟨e, hP⟩)
        | inr J => exact ⟨J, hP, hv J rfl⟩
      have hh := Classical.choose_spec hex
      constructor
      · exact hh.1
      · intro J hJ
        cases hJ
        exact hh.2

/-- Whenever the projected set has a singleton lift, the selected piece is a singleton. -/
theorem canonicalProjectedPiece_isSingleton (n a b : ℕ+)
    (S : Finset (PeriodicTile n a b)) (valid : StraightRow → Prop)
    (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J)
    (hs : ∃ e, S = projectedPieceTiles n a b (.inl e)) :
    ∃ e, canonicalProjectedPiece n a b S valid h = .inl e := by
  unfold canonicalProjectedPiece
  rw [dif_pos hs]
  exact ⟨_, rfl⟩

/-- A projected set with one tile is always assigned a singleton lift. -/
theorem canonicalProjectedPiece_card_one (n a b : ℕ+)
    (S : Finset (PeriodicTile n a b)) (valid : StraightRow → Prop)
    (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J)
    (hcard : S.card = 1) :
    ∃ e, canonicalProjectedPiece n a b S valid h = .inl e := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  apply canonicalProjectedPiece_isSingleton n a b S valid h
  obtain ⟨P, hP, _⟩ := h
  have hmem : q ∈ projectedPieceTiles n a b P := by rw [← hP, hq]; simp
  cases P with
  | inl e => exact ⟨e, hP⟩
  | inr J =>
      simp only [projectedPieceTiles, Finset.mem_image] at hmem
      obtain ⟨e, _, he⟩ := hmem
      exact ⟨e, by simp [hq, projectedPieceTiles, he]⟩

/-- If a direction-zero row is admissible and no singleton represents the set, it is selected. -/
theorem canonicalProjectedPiece_direction_zero (n a b : ℕ+)
    (S : Finset (PeriodicTile n a b)) (valid : StraightRow → Prop)
    (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J)
    (hs : ¬ ∃ e, S = projectedPieceTiles n a b (.inl e))
    (h0 : ∃ J, S = projectedPieceTiles n a b (.inr J) ∧ valid J ∧ J.direction = 0) :
    ∃ J, canonicalProjectedPiece n a b S valid h = .inr J ∧ J.direction = 0 := by
  unfold canonicalProjectedPiece
  rw [dif_neg hs, dif_pos h0]
  exact ⟨_, rfl, (Classical.choose_spec h0).2.2⟩

/-- With no admissible direction-zero row, any selected row has direction one. -/
theorem canonicalProjectedPiece_direction_one (n a b : ℕ+)
    (S : Finset (PeriodicTile n a b)) (valid : StraightRow → Prop)
    (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J)
    (hs : ¬ ∃ e, S = projectedPieceTiles n a b (.inl e))
    (h0 : ¬ ∃ J, S = projectedPieceTiles n a b (.inr J) ∧ valid J ∧ J.direction = 0) :
    ∃ J, canonicalProjectedPiece n a b S valid h = .inr J ∧ J.direction = 1 := by
  obtain ⟨J, hJ, hvalid⟩ : ∃ J, canonicalProjectedPiece n a b S valid h = .inr J ∧
      valid J := by
    cases hp : canonicalProjectedPiece n a b S valid h with
    | inl e => exact False.elim (hs ⟨e, by simpa [hp] using
        (canonicalProjectedPiece_spec n a b S valid h).1⟩)
    | inr J => exact ⟨J, rfl, (canonicalProjectedPiece_spec n a b S valid h).2 J hp⟩
  have hne : J.direction ≠ 0 := by
    intro hd
    exact h0 ⟨J, by simpa [hJ] using (canonicalProjectedPiece_spec n a b S valid h).1,
      hvalid, hd⟩
  exact ⟨J, hJ, Fin.eq_one_of_ne_zero J.direction hne⟩

/-- The selection depends on admissibility only for rows representing the given tile set. -/
theorem canonicalProjectedPiece_congr (n a b : ℕ+) (S : Finset (PeriodicTile n a b))
    (valid valid' : StraightRow → Prop)
    (h : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid J)
    (h' : ∃ P : StackCoverPiece,
      S = projectedPieceTiles n a b P ∧ ∀ J, P = .inr J → valid' J)
    (hv : ∀ J, S = projectedPieceTiles n a b (.inr J) → (valid J ↔ valid' J)) :
    canonicalProjectedPiece n a b S valid h = canonicalProjectedPiece n a b S valid' h' := by
  have hp : (fun J : StraightRow => S = projectedPieceTiles n a b (.inr J) ∧ valid J) =
      (fun J : StraightRow => S = projectedPieceTiles n a b (.inr J) ∧ valid' J) := by
    funext J
    apply propext
    exact ⟨fun ⟨he, hj⟩ => ⟨he, (hv J he).mp hj⟩,
      fun ⟨he, hj⟩ => ⟨he, (hv J he).mpr hj⟩⟩
  have hp0 : (fun J : StraightRow => S = projectedPieceTiles n a b (.inr J) ∧
      valid J ∧ J.direction = 0) =
      (fun J : StraightRow => S = projectedPieceTiles n a b (.inr J) ∧
      valid' J ∧ J.direction = 0) := by
    funext J
    apply propext
    exact ⟨fun ⟨he, hj, hd⟩ => ⟨he, (hv J he).mp hj, hd⟩,
      fun ⟨he, hj, hd⟩ => ⟨he, (hv J he).mpr hj, hd⟩⟩
  have choose_congr {P Q : StraightRow → Prop} (hP : ∃ x, P x)
      (hQ : ∃ x, Q x) (he : P = Q) : Classical.choose hP = Classical.choose hQ := by
    cases he
    rfl
  unfold canonicalProjectedPiece
  split
  · rfl
  · split
    · rename_i hs h0
      have h0' : ∃ J, S = projectedPieceTiles n a b (.inr J) ∧ valid' J ∧
          J.direction = 0 := by rw [← hp0]; exact h0
      rw [dif_pos h0']
      congr 1
      exact choose_congr _ _ hp0
    · rename_i hs h0
      have h0' : ¬ ∃ J, S = projectedPieceTiles n a b (.inr J) ∧ valid' J ∧
          J.direction = 0 := by rw [← hp0]; exact h0
      rw [dif_neg h0']
      congr 1
      exact choose_congr _ _ hp

end
end TiltedIsing.Impl.Transfer
