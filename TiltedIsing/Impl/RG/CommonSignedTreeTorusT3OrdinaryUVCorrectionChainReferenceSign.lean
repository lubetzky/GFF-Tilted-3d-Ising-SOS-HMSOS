-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainLayout
import Mathlib.Tactic

/-! # The reference concatenation sign in native grouped labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- From grouped labels to positions in the primitive-then-pair word.
Interleave the two contracted blocks, then move the four primitive
positions to the front. -/
@[expose] def physicalT3ChainPack (n : ℕ) : Equiv.Perm (Fin (n+n+4)) :=
  finRotate (n+n+4) ^ 4 *
    finSumFinEquiv.permCongr ((physicalT3CorrectionPairShuffle n).sumCongr 1)

private theorem pack_sign (n : ℕ) :
    (physicalT3ChainPack n).sign = (physicalT3CorrectionPairShuffle n).sign := by
  have h : (finRotate (n+n+4)).sign ^ 4 = 1 := by
    rcases Int.units_eq_one_or ((finRotate (n+n+4)).sign) with h | h <;> norm_num [h]
  rw [physicalT3ChainPack, map_mul, map_pow, h, one_mul, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, map_one, mul_one]

private theorem rotatePow_val (n : ℕ) (i : Fin (n+1)) (k : ℕ) :
    (((finRotate (n+1))^k) i).val = (i.val+k) % (n+1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.add_def, Fin.val_mk, ih]
    rw [Fin.val_one', ← Nat.add_mod, Nat.add_assoc]

/-- The unrotated primitive position is the corresponding member of
the first four slots of the concatenated word. -/
theorem physicalT3_chainPack_receiving (n : ℕ) (l : Fin 4) :
    physicalT3ChainPack n (Fin.natAdd (n+n) l) = Fin.castLE (by omega) l := by
  have h : (finSumFinEquiv.permCongr
      ((physicalT3CorrectionPairShuffle n).sumCongr (1 : Equiv.Perm (Fin 4))))
      (Fin.natAdd (n+n) l) = Fin.natAdd (n+n) l := by
    change (finSumFinEquiv.permCongr
      ((physicalT3CorrectionPairShuffle n).sumCongr (1 : Equiv.Perm (Fin 4))))
      (finSumFinEquiv (Sum.inr l)) = _
    simp [Equiv.permCongr_apply]
  rw [physicalT3ChainPack, Equiv.Perm.mul_apply, h]
  apply Fin.ext
  rw [rotatePow_val (n+n+3)]
  simp only [Fin.val_natAdd, Fin.val_castLE]
  rw [show n+n+l.val+4 = l.val+(n+n+4) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by have := l.isLt; omega)]

/-- Contracted slots are adjacent in the primitive-then-pair packing,
with the black slot first. -/
theorem physicalT3_chainPack_pair (n : ℕ) (s : Fin n) (c : Fin 2) :
    (physicalT3ChainPack n (Fin.castAdd 4
      (if c = 0 then Fin.castAdd n s else Fin.natAdd n s))).val = 4 + 2*s.val + c.val := by
  let h := if c = 0 then Fin.castAdd n s else Fin.natAdd n s
  have hs : (physicalT3CorrectionPairShuffle n h).val = 2*s.val + c.val := by
    fin_cases c
    · change (physicalT3CorrectionPairShuffle n (Fin.castAdd n s)).val = _
      unfold physicalT3CorrectionPairShuffle
      rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
      exact Nat.zero_add _
    · change (physicalT3CorrectionPairShuffle n (Fin.natAdd n s)).val = _
      unfold physicalT3CorrectionPairShuffle
      rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
      change 1 + 2*s.val = 2*s.val + 1
      omega
  have hblock : (finSumFinEquiv.permCongr
      ((physicalT3CorrectionPairShuffle n).sumCongr (1 : Equiv.Perm (Fin 4))))
      (Fin.castAdd 4 h) = Fin.castAdd 4 (physicalT3CorrectionPairShuffle n h) := by
    change (finSumFinEquiv.permCongr
      ((physicalT3CorrectionPairShuffle n).sumCongr (1 : Equiv.Perm (Fin 4))))
      (finSumFinEquiv (Sum.inl h)) = _
    simp [Equiv.permCongr_apply]
  change (physicalT3ChainPack n (Fin.castAdd 4 h)).val = _
  rw [physicalT3ChainPack, Equiv.Perm.mul_apply, hblock, rotatePow_val]
  simp only [Fin.val_castAdd, hs]
  rw [Nat.mod_eq_of_lt (by have := s.isLt; have := c.isLt; omega)]
  omega

/-- The reference concatenation reads the original grouped labels in
primitive-then-pair order, after the chain receiving rotation. -/
@[expose] def physicalT3ChainReferenceConcat {n : ℕ} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n) :
    Equiv.Perm (Fin (n+n+4)) :=
  (physicalT3ChainGroupedLabels edge).permCongr
    (physicalT3ChainOccurrenceSlots length black).symm * (physicalT3ChainPack n).symm

/-- Evaluating the reference concatenation at a packed original slot
returns its original grouped occurrence label. -/
theorem physicalT3_chainReferenceConcat_apply {n : ℕ} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (slot : PhysicalT3CorrectionPairSlots length) :
    physicalT3ChainReferenceConcat length black edge
        (physicalT3ChainPack n (physicalT3ChainGroupedLabels edge slot)) =
      (physicalT3ChainGroupedSlots black edge).symm slot := by
  simp only [physicalT3ChainReferenceConcat, Equiv.Perm.mul_apply, Equiv.symm_apply_apply,
    Equiv.permCongr_apply, physicalT3ChainGroupedSlots, Equiv.symm_trans,
    Equiv.trans_apply, Equiv.symm_symm]

/-- The reference permutation lists the primitive first and then the
quadratic children in edge order, with black first in each child. -/
theorem physicalT3_chainReferenceConcat_ofFn {n : ℕ} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n) :
    let group := (physicalT3ChainGroupedSlots black edge).symm
    List.ofFn (physicalT3ChainReferenceConcat length black edge) =
      List.ofFn (fun l : Fin 4 => group (.inl l)) ++
        (List.ofFn (fun k : Fin n => List.ofFn (fun j : Fin 2 =>
          group (.inr (edge.symm k,decide (j = 0)))))).flatten := by
  intro group
  let base := physicalT3ChainReferenceConcat length black edge
  have hn : n+n+4 = 4+n*2 := by omega
  let base' : Fin (4+n*2) → Fin (n+n+4) := base ∘ Fin.cast hn.symm
  change List.ofFn base = _
  rw [List.ofFn_congr hn]
  change List.ofFn base' = _
  rw [List.ofFn_add (n := 4) (m := n*2),
    List.ofFn_mul (fun i : Fin (n*2) => base' (Fin.natAdd 4 i))]
  congr 1
  · apply congrArg List.ofFn
    funext l
    change base (Fin.cast hn.symm (Fin.castAdd (n*2) l)) = group (.inl l)
    have h : Fin.cast hn.symm (Fin.castAdd (n*2) l) =
        physicalT3ChainPack n (physicalT3ChainGroupedLabels edge (.inl l)) := by
      change _ = physicalT3ChainPack n (Fin.natAdd (n+n) l)
      rw [physicalT3_chainPack_receiving]
      exact Fin.ext rfl
    rw [h]
    exact physicalT3_chainReferenceConcat_apply length black edge (.inl l)
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext k
    apply congrArg List.ofFn
    funext j
    let t : PhysicalT3CorrectionPairSlots length := .inr (edge.symm k,decide (j = 0))
    have h : (physicalT3ChainPack n (physicalT3ChainGroupedLabels edge t)).val =
        4 + 2*k.val + j.val := by
      have harg : physicalT3ChainGroupedLabels edge t =
          Fin.castAdd 4 (if j = 0 then Fin.castAdd n k else Fin.natAdd n k) := by
        fin_cases j <;> simp [t, physicalT3ChainGroupedLabels]
      rw [harg]
      exact physicalT3_chainPack_pair n k j
    change base _ = group t
    rw [show (Fin.cast hn.symm (Fin.natAdd 4 ⟨k.val * 2 + j.val, by have := k.isLt; have := j.isLt; omega⟩)) =
      physicalT3ChainPack n (physicalT3ChainGroupedLabels edge t) by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd, h]
        omega]
    exact physicalT3_chainReferenceConcat_apply length black edge t

/-- The reference sign times the native Wick pair normalization is one
minus sign per chain insertion. This calculation uses the actual
permutation of labelled contracted and receiving occurrences. -/
theorem physicalT3_chainReferenceConcat_sign {n : ℕ} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n) :
    ((physicalT3ChainReferenceConcat length black edge).sign : ℂ) *
      Grassmann.pairNormalization n = (-1 : ℂ) ^ ∑ l, length l := by
  simp only [physicalT3ChainReferenceConcat, map_mul, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_symm, pack_sign, Units.val_mul, Int.cast_mul, mul_assoc]
  rw [physicalT3_correctionPairShuffle_mul_pairNormalization, mul_one,
    physicalT3ChainOccurrenceSlots, physicalT3_correctionPairRotation_sign]
  simp

end TiltedIsing.Impl.RG.Packet3
