-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! # Determinants of hard mixtures of nested incidence columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix

private theorem signedIncidence_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hentry : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (hpos : ∀ i j k, A i j = 1 → A i k = 1 → j = k)
    (hneg : ∀ i j k, A i j = -1 → A i k = -1 → j = k) : ‖A.det‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hsum : ∀ i, ∑ j, A i j = 0
    · have hz : A *ᵥ (fun _ => (1 : ℂ)) = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
        exact hsum i
      rw [Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i := 0) (one_mem _)]
      simp
    · push_neg at hsum
      obtain ⟨i,hi⟩ := hsum
      have hj : ∃ j, A i j ≠ 0 := by
        by_contra! h
        exact hi (by simp [h])
      obtain ⟨j,hj⟩ := hj
      obtain hj' | hj' := (hentry i j).resolve_left hj
      · have hz (k : Fin (n+1)) (hk : k ≠ j) : A i k = 0 := by
          rcases hentry i k with h | h | h
          · exact h
          · exact False.elim (hk (hpos i k j h hj'))
          · exfalso
            apply hi
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
              Finset.sum_eq_single k]
            · simp [h,hj']
            · intro l hl hl'
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              rcases hentry i l with hh | hh | hh
              · exact hh
              · exact False.elim (hlj (hpos i l j hh hj'))
              · exact False.elim (hl' (hneg i l k hh h))
            · simp [hk]
        have he : ‖A.det‖ = ‖(A.submatrix i.succAbove j.succAbove).det‖ := by
          rw [det_succ_row A i, Finset.sum_eq_single j]
          · simp [hj',norm_mul]
          · intro k _ hk
            simp [hz k hk]
          · simp
        rw [he]
        exact ih _ (fun a b => hentry (i.succAbove a) (j.succAbove b))
          (fun a b c hb hc => Fin.succAbove_right_injective (hpos _ _ _ hb hc))
          (fun a b c hb hc => Fin.succAbove_right_injective (hneg _ _ _ hb hc))
      · have hz (k : Fin (n+1)) (hk : k ≠ j) : A i k = 0 := by
          rcases hentry i k with h | h | h
          · exact h
          · exfalso
            apply hi
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
              Finset.sum_eq_single k]
            · simp [h,hj']
            · intro l hl hl'
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              rcases hentry i l with hh | hh | hh
              · exact hh
              · exact False.elim (hl' (hpos i l k hh h))
              · exact False.elim (hlj (hneg i l j hh hj'))
            · simp [hk]
          · exact False.elim (hk (hneg i k j h hj'))
        have he : ‖A.det‖ = ‖(A.submatrix i.succAbove j.succAbove).det‖ := by
          rw [det_succ_row A i, Finset.sum_eq_single j]
          · simp [hj',norm_mul]
          · intro k _ hk
            simp [hz k hk]
          · simp
        rw [he]
        exact ih _ (fun a b => hentry (i.succAbove a) (j.succAbove b))
          (fun a b c hb hc => Fin.succAbove_right_injective (hpos _ _ _ hb hc))
          (fun a b c hb hc => Fin.succAbove_right_injective (hneg _ _ _ hb hc))

/-- For a binary choice of nested column families, the mixed incidence
determinant has norm at most one. The laminar hypothesis is imposed
within each family. Thus it permits intersections between a planar
lift class and a class of the quotient. This applies with columns
selected from different forest thresholds. -/
theorem vacuumFirstChange_laminarColumnMix_det_le
    {n : ℕ} (side : Fin n → Bool) (S : Fin n → Finset (Fin n))
    (hS : ∀ j k i, side j = side k → i ∈ S j → i ∈ S k → S j ⊆ S k ∨ S k ⊆ S j) :
    ‖(Matrix.of fun i j => if i ∈ S j then (1 : ℂ) else 0).det‖ ≤ 1 := by
  classical
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => if i ∈ S j then 1 else 0
  change ‖A.det‖ ≤ 1
  by_cases hDistinct : ∀ j k, side j = side k → S j = S k → j = k
  swap
  · push_neg at hDistinct
    obtain ⟨j,k,_,he,hne⟩ := hDistinct
    rw [det_zero_of_column_eq (M := A) hne (fun i => by simp only [A,he])]
    simp
  let Z : Matrix (Fin n) (Fin n) ℂ :=
    fun j k => if side j = side k ∧ S j ⊆ S k then 1 else 0
  have hZ : Z.det = 1 := by
    rw [det_apply', Finset.sum_eq_single 1]
    · simp [Z]
    · intro σ _ hσ
      have hfail : ∃ j, ¬ (side (σ j) = side j ∧ S (σ j) ⊆ S j) := by
        by_contra! h
        have fn (j : Fin n) := Finset.card_le_card (h j).2
        have hf : (∑ j, (S (σ j)).card) = ∑ j, (S j).card :=
          Equiv.sum_comp σ (fun j => (S j).card)
        have hEq (j : Fin n) : (S (σ j)).card = (S j).card := by
          by_contra hne
          have hlt := lt_of_le_of_ne (fn j) hne
          have := Finset.sum_lt_sum (s := Finset.univ) (fun a _ => fn a)
            ⟨j,Finset.mem_univ _,hlt⟩
          exact this.ne hf
        apply hσ
        apply Equiv.ext
        intro j
        exact hDistinct (σ j) j (h j).1 (Finset.eq_of_subset_of_card_le (h j).2 (hEq j).ge)
      obtain ⟨j,hj⟩ := hfail
      have hz : (∏ i, Z (σ i) i) = 0 :=
        Finset.prod_eq_zero (f := fun i => Z (σ i) i) (Finset.mem_univ j) (by simp [Z,hj])
      rw [hz,mul_zero]
    · simp
  let F (i : Fin n) (b : Bool) := Finset.univ.filter fun j => side j = b ∧ i ∈ S j
  let minCol (i : Fin n) (b : Bool) : Option (Fin n) :=
    if h : (F i b).Nonempty then some (Finset.exists_min_image (F i b) (fun j => (S j).card) h).choose
    else none
  have hmin (i : Fin n) (b : Bool) (h : (F i b).Nonempty) :
      ∃ j, minCol i b = some j ∧ side j = b ∧ i ∈ S j ∧
        ∀ k, side k = b → i ∈ S k → S j ⊆ S k := by
    let hExist := Finset.exists_min_image (F i b) (fun j => (S j).card) h
    let j := hExist.choose
    have hj := (Finset.mem_filter.mp hExist.choose_spec.1).2
    refine ⟨j, by simp only [minCol, dite_eq_left h, j], hj.1, hj.2, ?_⟩
    intro k hkb hik
    rcases hS j k i (hj.1.trans hkb.symm) hj.2 hik with hs | hs
    · exact hs
    · have hCard := hExist.choose_spec.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkb,hik⟩)
      exact (Finset.eq_of_subset_of_card_le hs hCard).ge
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if minCol i (side j) = some j then if side j then 1 else -1 else 0
  let E : Matrix (Fin n) (Fin n) ℂ := fun j k => if j = k then if side j then 1 else -1 else 0
  have hBE : B * Z = A * E := by
    ext i k
    have hE : (A * E) i k = A i k * (if side k then 1 else -1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [E]
      · intro j _ hj
        simp [E, hj]
      · simp
    rw [hE, Matrix.mul_apply]
    by_cases hF : (F i (side k)).Nonempty
    · obtain ⟨j,hj,hjs,hji,hjk⟩ := hmin i (side k) hF
      rw [Finset.sum_eq_single j]
      · have hB : B i j = if side k then 1 else -1 := by
          simp only [B, hjs, hj, ite_true]
        by_cases hik : i ∈ S k
        · simp only [hB, Z, hjs, true_and, hjk k rfl hik, ite_true, A, hik, mul_one, one_mul]
        · have hn : ¬ S j ⊆ S k := fun h => hik (h hji)
          simp only [hB, Z, hjs, true_and, hn, ite_false, mul_zero, A, hik, zero_mul]
      · intro l _ hl
        by_cases hls : side l = side k
        · simp [B,Z,hls,hj,Ne.symm hl]
        · simp [Z,hls]
      · simp
    · have hik : i ∉ S k := fun hk => hF ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hk⟩⟩
      rw [show A i k = 0 by simp [A,hik], zero_mul]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjs : side j = side k
      · simp [B, hjs, minCol, hF]
      · simp [Z,hjs]
  have hE : ‖E.det‖ = 1 := by
    have he : E = Matrix.diagonal (fun j => if side j then (1 : ℂ) else -1) := by
      ext j k
      by_cases h : j = k <;> simp [E,h,Matrix.diagonal_apply]
    rw [he,det_diagonal,norm_prod]
    apply Finset.prod_eq_one
    intro j _
    by_cases h : side j <;> simp [h]
  have hA : ‖B.det‖ = ‖A.det‖ := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => ‖M.det‖) hBE
    simpa only [det_mul, norm_mul, hZ, norm_one, hE, mul_one] using h
  rw [← hA]
  apply signedIncidence_det_le
  · intro i j
    unfold B
    split_ifs <;> simp
  · intro i j k hj hk
    have h₁ (l : Fin n) (hl : B i l = 1) : side l = true ∧ minCol i true = some l := by
      unfold B at hl
      split_ifs at hl with h hs
      · exact ⟨hs, by rwa [hs] at h⟩
      · exact False.elim (by norm_num at hl)
      · exact False.elim (by norm_num at hl)
    exact Option.some.inj ((h₁ j hj).2.symm.trans (h₁ k hk).2)
  · intro i j k hj hk
    have h₁ (l : Fin n) (hl : B i l = -1) : side l = false ∧ minCol i false = some l := by
      unfold B at hl
      split_ifs at hl with h hs
      · exact False.elim (by norm_num at hl)
      · have hb : side l = false := Bool.eq_false_iff.mpr hs
        exact ⟨hb, by rwa [hb] at h⟩
      · exact False.elim (by norm_num at hl)
    exact Option.some.inj ((h₁ j hj).2.symm.trans (h₁ k hk).2)

end TiltedIsing.Impl.RG.Packet3

