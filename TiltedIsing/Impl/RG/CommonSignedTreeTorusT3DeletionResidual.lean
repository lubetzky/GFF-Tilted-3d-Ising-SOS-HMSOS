-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3DeletionRelabel
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Residual owners and signs under native BBF relabelling -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Equiv

/-- Deleting a pivot contributes the parity of its old and new
positions to the sign of the permutation on the complement. -/
theorem physicalT3DeleteSlotPerm_sign {q : ℕ} (π : Perm (Fin (q + 1)))
    (i : Fin (q + 1)) :
    (-1 : ℤˣ) ^ (π i).val * (physicalT3DeleteSlotPerm π i).sign =
      (-1 : ℤˣ) ^ i.val * π.sign := by
  cases q with
  | zero =>
    have hp : π = Equiv.refl _ := Equiv.ext fun j => Fin.ext (by
      have hj := j.isLt
      have hk := (π j).isLt
      omega)
    have hd : physicalT3DeleteSlotPerm π i = Equiv.refl _ :=
      Equiv.ext fun j => Fin.elim0 j
    rw [hd, hp]
    simp only [Equiv.refl_apply, Perm.sign_refl, mul_one]
  | succ q =>
    have he : (Perm.decomposeFin'Symm i (Equiv.refl _)).trans π =
        Perm.decomposeFin'Symm (π i) (physicalT3DeleteSlotPerm π i) := by
      ext j : 1
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · simp only [Equiv.trans_apply, Perm.decomposeFin'Symm_succ, Equiv.refl_apply]
        exact (physicalT3DeleteSlotPerm_apply π i k).symm
    have hs := congrArg Perm.sign he
    simpa only [Perm.sign_trans, Perm.sign_decomposeFin'Symm, Perm.sign_refl, mul_one,
      mul_comm π.sign] using hs.symm

/-- All residual owners survive relabelling, including those never
selected by the tree. The complement signs compensate the change in
deletion sign. -/
theorem physicalT3DeletionRelabel_residual {q r : ℕ}
    (b w : Perm (Fin q)) (h : ContractionHistory q r) :
    let h' := physicalT3DeletionRelabel r q b w h
    ∃ rb rw : Perm (Fin (q - r)),
      (∀ i, contractionResidualBlack h' (rb i) = b (contractionResidualBlack h i)) ∧
      (∀ j, contractionResidualWhite h' (rw j) = w (contractionResidualWhite h j)) ∧
      contractionHistorySign h' * rb.sign * rw.sign = contractionHistorySign h * b.sign * w.sign := by
  induction r generalizing q with
  | zero => exact ⟨b, w, fun _ => rfl, fun _ => rfl, rfl⟩
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      let u := physicalT3DeleteSlotPerm b i
      let v := physicalT3DeleteSlotPerm w j
      let h' := physicalT3DeletionRelabel r q u v h
      obtain ⟨rb, rw, hb, hw, hs⟩ := ih u v h
      let cast := finCongr (Nat.succ_sub_succ_eq_sub q r)
      let lb := cast.symm.permCongr rb
      let lw := cast.symm.permCongr rw
      change ∃ rb rw : Perm (Fin (q + 1 - (r + 1))),
        (∀ k, contractionResidualBlack (r := r + 1) (q := q + 1) (b i, w j, h') (rb k) =
          b (contractionResidualBlack (r := r + 1) (q := q + 1) (i, j, h) k)) ∧
        (∀ k, contractionResidualWhite (r := r + 1) (q := q + 1) (b i, w j, h') (rw k) =
          w (contractionResidualWhite (r := r + 1) (q := q + 1) (i, j, h) k)) ∧ _
      refine ⟨lb, lw, ?_, ?_, ?_⟩
      · intro k
        have hcast : cast (lb k) = rb (cast k) := cast.apply_symm_apply _
        change (b i).succAbove (contractionResidualBlack h' (cast (lb k))) =
          b (i.succAbove (contractionResidualBlack h (cast k)))
        rw [hcast, hb, physicalT3DeleteSlotPerm_apply]
      · intro k
        have hcast : cast (lw k) = rw (cast k) := cast.apply_symm_apply _
        change (w j).succAbove (contractionResidualWhite h' (cast (lw k))) =
          w (j.succAbove (contractionResidualWhite h (cast k)))
        rw [hcast, hw, physicalT3DeleteSlotPerm_apply]
      · have hb := physicalT3DeleteSlotPerm_sign b i
        have hw := physicalT3DeleteSlotPerm_sign w j
        change ((-1 : ℤˣ) ^ ((b i).val + (w j).val) * contractionHistorySign h') *
            lb.sign * lw.sign =
          ((-1 : ℤˣ) ^ (i.val + j.val) * contractionHistorySign h) * b.sign * w.sign
        rw [Perm.sign_permCongr, Perm.sign_permCongr]
        calc
          _ = ((-1 : ℤˣ) ^ (b i).val * (-1 : ℤˣ) ^ (w j).val) *
              (contractionHistorySign h' * rb.sign * rw.sign) := by rw [pow_add]; ac_rfl
          _ = contractionHistorySign h *
              (((-1 : ℤˣ) ^ (b i).val * u.sign) * ((-1 : ℤˣ) ^ (w j).val * v.sign)) := by
                rw [hs]; ac_rfl
          _ = _ := by rw [hb, hw, pow_add]; ac_rfl

end TiltedIsing.Impl.RG.Packet3

