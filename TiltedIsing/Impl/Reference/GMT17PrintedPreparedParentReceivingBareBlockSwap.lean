-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRetainedOrder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopShuffleSign
import Mathlib.Tactic

/-! # The block exchange in the printed contour shuffle -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

/-- Convert the fast-then-retained chart order to the retained-then-fast
order used in the printed shuffle. Both block orders are preserved. -/
@[expose] def bareRetainedBlockSwap (f n : ℕ) : Equiv.Perm (Fin (f + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin f) (Fin n)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm n f))))

theorem bareRetainedBlockSwap_fast_val {f n : ℕ} (i : Fin f) :
    (bareRetainedBlockSwap f n (Fin.castAdd n i)).val = n + i.val := by
  unfold bareRetainedBlockSwap
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem bareRetainedBlockSwap_retained_val {f n : ℕ} (i : Fin n) :
    (bareRetainedBlockSwap f n (Fin.natAdd f i)).val = i.val := by
  unfold bareRetainedBlockSwap
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Reversing the order of these two blocks contributes exactly one
exchange for each fast-retained pair. For positive even retained
degrees this sign is one. -/
theorem bareRetainedBlockSwap_sign (f n : ℕ) :
    (Equiv.Perm.sign (bareRetainedBlockSwap f n) : ℂ) = (-1 : ℂ) ^ (f * n) := by
  classical
  let σ := bareRetainedBlockSwap f n
  let E : Fin f × Fin n ↪ (Σ _ : Fin (f + n), Fin (f + n)) :=
    ⟨fun p => ⟨Fin.natAdd f p.2, Fin.castAdd n p.1⟩, by
      rintro ⟨i,j⟩ ⟨k,l⟩ h
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · exact congrArg (fun p : Σ _ : Fin (f + n), Fin (f + n) => p.2.val) h
      · have hh := congrArg (fun p : Σ _ : Fin (f + n), Fin (f + n) => p.1.val) h
        change f + j.val = f + l.val at hh
        exact Nat.add_left_cancel hh⟩
  let S := (Equiv.Perm.finPairsLT (f + n)).filter fun p => σ p.1 < σ p.2
  have hS : S = Finset.univ.map E := by
    ext ⟨i,j⟩
    simp only [S, Finset.mem_filter, Equiv.Perm.mem_finPairsLT, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h₁,h₂⟩
      have h (k : Fin (f + n)) :
          (∃ a : Fin f, k = Fin.castAdd n a) ∨ (∃ b : Fin n, k = Fin.natAdd f b) := by
        exact Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) k
      rcases h i with ⟨a,rfl⟩ | ⟨b,rfl⟩ <;> rcases h j with ⟨c,rfl⟩ | ⟨d,rfl⟩
      · simp only [Fin.lt_def, Fin.val_castAdd] at h₁
        simp only [σ, Fin.lt_def, bareRetainedBlockSwap_fast_val] at h₂
        omega
      · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h₁
        omega
      · exact ⟨(c,b), rfl⟩
      · simp only [Fin.lt_def, Fin.val_natAdd] at h₁
        simp only [σ, Fin.lt_def, bareRetainedBlockSwap_retained_val] at h₂
        omega
    · rintro ⟨⟨i,j⟩, h⟩
      cases h
      constructor
      · change i.val < f + j.val
        omega
      · change (σ (Fin.natAdd f j)).val < (σ (Fin.castAdd n i)).val
        simp only [σ, bareRetainedBlockSwap_retained_val, bareRetainedBlockSwap_fast_val]
        omega
  change (Equiv.Perm.sign σ : ℂ) = _
  rw [GMT17Native.finPermutation_sign_eq_inversions]
  change (-1 : ℂ)^S.card = _
  rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The original incoming word has the retained degree plus the size of
the fast complement. -/
theorem barePrinted_slotLength {s d : ℕ} (A : GMT17Native.PlaneWickDatum s d) :
    (GMT17Native.planeSlots A.degree).length =
      (GMT17Native.planeInternalSlots A).length + 2 * (d + 1) := by
  have h := (GMT17Native.planeSlots_perm_selected A).length_eq
  simpa only [List.length_append, List.length_ofFn, Nat.add_comm] using h

open GMT17Native

/-- Complete a printed retained selection in fast-first order, using the
original printed order on the complement. The sign is the printed
external shuffle because the retained degree is even. -/
theorem printedPreparedBare_fastFirstShuffle {s d : ℕ} (A : PlaneWickDatum s d) :
    let l := planeSlots A.degree
    let f := (planeInternalSlots A).length
    let n := 2 * (d + 1)
    let hL := barePrinted_slotLength A
    ∃ σ : Equiv.Perm (Fin (f + n)),
      (∀ i : Fin n, l.get (Fin.cast hL.symm (σ (Fin.natAdd f i))) = A.external i) ∧
      (∀ i : Fin f, l.get (Fin.cast hL.symm (σ (Fin.castAdd n i))) =
        (planeInternalSlots A).get i) ∧
      (Equiv.Perm.sign σ : ℂ) = planeExternalSign A := by
  intro l f n hL
  let k := List.ofFn (fun i => A.external i) ++ planeInternalSlots A
  let h := planeSlots_perm_selected A
  let E := List.Nodup.getEquivOfForallMemList l (planeSlots_nodup A.degree) (fun _ => planeSlots_mem _)
  let F := List.Nodup.getEquivOfForallMemList k (h.nodup_iff.mp (planeSlots_nodup A.degree))
      (fun i => h.mem_iff.mp (planeSlots_mem i))
  have hK : f + n = k.length := hL.symm.trans h.length_eq
  let base := (finCongr hK).trans (F.trans (E.symm.trans (finCongr hL)))
  let P := (E.trans F.symm).trans (finCongr h.length_eq.symm)
  have hP : base = (finCongr hL).permCongr P.symm := by
    ext i
    simp only [base, P, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, finCongr_apply, finCongr_symm, Fin.cast_cast]
  have hS : (Equiv.Perm.sign base : ℂ) = planeExternalSign A := by
    rw [hP, Equiv.Perm.sign_permCongr, show P.symm = P⁻¹ from rfl, Equiv.Perm.sign_inv]
    exact (planeExternalSign_eq_signature A).symm
  have hGet (i : Fin (f + n)) : l.get (Fin.cast hL.symm (base i)) =
      k.get (Fin.cast hK i) := by
    change E (Fin.cast hL.symm (Fin.cast hL (E.symm (F (Fin.cast hK i))))) = F (Fin.cast hK i)
    rw [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
  let σ := base * bareRetainedBlockSwap f n
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i
    rw [show σ (Fin.natAdd f i) = base (bareRetainedBlockSwap f n (Fin.natAdd f i)) from rfl,
      hGet]
    simp only [List.get_eq_getElem, Fin.val_cast, bareRetainedBlockSwap_retained_val, k]
    rw [List.getElem_append_left (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  · intro i
    rw [show σ (Fin.castAdd n i) = base (bareRetainedBlockSwap f n (Fin.castAdd n i)) from rfl,
      hGet]
    simp only [List.get_eq_getElem, Fin.val_cast, bareRetainedBlockSwap_fast_val, k]
    rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, n, Nat.add_sub_cancel_left]
  · change (Equiv.Perm.sign (base * bareRetainedBlockSwap f n) : ℂ) = _
    rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hS, bareRetainedBlockSwap_sign]
    have hpow : (-1 : ℂ)^(f * n) = 1 := by
      dsimp only [n]
      rw [show f * (2 * (d + 1)) = 2 * (f * (d + 1)) by ring,
        pow_mul]
      norm_num
    rw [hpow, mul_one]

end TiltedIsing.Impl.Reference.GMT17Printed
