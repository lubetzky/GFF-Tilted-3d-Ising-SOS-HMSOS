-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerInsertion
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Separation through the original reference dots at all insertion stages -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem cylSupports_separated_of_collars {Λ : Type} [AddCommGroup Λ]
    {P : Λ →+ Cube} {i : Fin 3} {A B : Set (CylAxisSquareTorus P i)} {Face : Type}
    {V W : Finset Face} (h : Disjoint V W) (f : Square → Face)
    (hA : ∀ v ∈ nbhd2 (cylAxisSupportLift P i A), f v ∈ V)
    (hB : ∀ v ∈ nbhd2 (cylAxisSupportLift P i B), f v ∈ W)
    (x y : CylAxisSquareTorus P i) (hx : x ∈ A) (hy : y ∈ B) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj P i x y) := by
  intro ha
  obtain ⟨v, w, hv, hw, hadj⟩ :
      ∃ v w : Square, (QuotientAddGroup.mk v : CylAxisSquareTorus P i) = x ∧
        QuotientAddGroup.mk w = y ∧ (v = w ∨ SqStarAdj v w) := by
    rcases ha with rfl | ha
    · obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨v, v, hv, hv, Or.inl rfl⟩
    · obtain ⟨v, w, hv, hw, ha⟩ := ha
      exact ⟨v, w, hv, hw, Or.inr ha⟩
  have hvA : v ∈ cylAxisSupportLift P i A := by
    change QuotientAddGroup.mk v ∈ A
    rwa [hv]
  have hwB : w ∈ cylAxisSupportLift P i B := by
    change QuotientAddGroup.mk w ∈ B
    rwa [hw]
  have hd : sqStarDist v w ≤ 2 := by
    rcases hadj with rfl | hadj
    · simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, hadj.2]
      decide
  exact Finset.disjoint_left.mp h (hA v (mem_nbhd2_of_sqStarDist_le hvA (by
    simp [sqStarDist_eq_supDist]))) (hB v (mem_nbhd2_of_sqStarDist_le hwB hd))

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))

local notation "Pₛ" => auxiliaryPeriodMap S

include h in
/-- Actual inner states of separate auxiliary histories have nonincident quotient supports
whenever their histories' expanded footprints are disjoint. -/
theorem auxiliaryInnerSupports_cross_separated
    (a : CylHistoryInnerDefect X.history.lower) (b : CylHistoryInnerDefect Y.history.lower)
    (x y : CylAxisSquareTorus Pₛ 1) (hx : x ∈ a.val.support) (hy : y ∈ b.val.support) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj Pₛ 1 x y) :=
  cylSupports_separated_of_collars h (fun v => cylOrientedFace Pₛ (auxiliaryInnerReferenceDot S v))
    (auxiliaryInnerCollar_dot_mem X a) (auxiliaryInnerCollar_dot_mem Y b) x y hx hy

include h in
/-- Actual vertical states of separate auxiliary histories have nonincident quotient
supports whenever their histories' expanded footprints are disjoint. -/
theorem auxiliaryVerticalSupports_cross_separated
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (a : ↥X.history.verticalDefects) (b : ↥Y.history.verticalDefects)
    (x y : CylAxisSquareTorus Pₛ 2) (hx : x ∈ a.val.support) (hy : y ∈ b.val.support) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj Pₛ 2 x y) :=
  cylSupports_separated_of_collars h
    (fun v => cylOrientedFace Pₛ (columnReferenceFace (auxiliaryReference S) v))
    (auxiliaryVerticalCollar_dot_mem X hS a) (auxiliaryVerticalCollar_dot_mem Y hS b) x y hx hy

end
end TiltedIsing.Impl.Interface
