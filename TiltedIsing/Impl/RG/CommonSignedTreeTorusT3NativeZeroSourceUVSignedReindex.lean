-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryReindex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryReindex
import Mathlib.Tactic

/-! # The cofactor sign under a change of planar UV occurrence order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Matrix

private theorem sign_eq_deleted_sign {n : ℕ}
    (b : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) (B : Equiv.Perm (Fin n))
    (hB : ∀ j, (b i).succAbove (B j) = b (i.succAbove j)) :
    Equiv.Perm.sign b = (-1 : ℤˣ) ^ (i.val + (b i).val) * Equiv.Perm.sign B := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := (1 : Matrix _ _ ℤ).submatrix b id
  have hM : M.det = (Equiv.Perm.sign b : ℤ) := by
    simp [M, Matrix.det_permute]
  have hSub : M.submatrix i.succAbove (b i).succAbove = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix B id := by
    ext a d
    simp only [M, Matrix.submatrix_apply, id_eq, ← hB, Fin.succAbove_right_injective.eq_iff,
      Matrix.one_apply]
  rw [Matrix.det_succ_row M i, Finset.sum_eq_single (b i)] at hM
  · rw [hSub] at hM
    apply Units.ext
    simpa [M, Matrix.det_permute, Matrix.one_apply] using hM.symm
  · intro j _ hj
    simp [M, Ne.symm hj]
  · simp

/-- When the two complete colour lists are relabelled, the change in
the cofactor sign and the sign of the remaining row and column
permutations multiply to the sign of the two original relabellings. -/
theorem physicalT3_nativeUVHistory_reindex_sign
    {q r : ℕ} (b w : Equiv.Perm (Fin q)) (h : ContractionHistory q r) :
    ∃ h' : ContractionHistory q r,
      contractionHistoryBlack h' = (contractionHistoryBlack h).map b ∧
      contractionHistoryWhite h' = (contractionHistoryWhite h).map w ∧
      ∃ B W : Equiv.Perm (Fin (q-r)),
        (∀ i, b (contractionResidualBlack h i) = contractionResidualBlack h' (B i)) ∧
        (∀ i, w (contractionResidualWhite h i) = contractionResidualWhite h' (W i)) ∧
        contractionHistorySign h * Equiv.Perm.sign B * Equiv.Perm.sign W =
          Equiv.Perm.sign b * Equiv.Perm.sign w * contractionHistorySign h' := by
  induction r generalizing q with
  | zero =>
    exact ⟨h, by simp [contractionHistoryBlack], by simp [contractionHistoryWhite],
      b, w, fun _ => rfl, fun _ => rfl, by simp [contractionHistorySign]⟩
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      let b₀ := vacuumPlanar_removedSlot b.toEmbedding i
      let w₀ := vacuumPlanar_removedSlot w.toEmbedding j
      let b' : Equiv.Perm (Fin q) := Equiv.ofBijective b₀ ((Fintype.bijective_iff_injective_and_card b₀).mpr ⟨b₀.injective, rfl⟩)
      let w' : Equiv.Perm (Fin q) := Equiv.ofBijective w₀ ((Fintype.bijective_iff_injective_and_card w₀).mpr ⟨w₀.injective, rfl⟩)
      have hba a : (b i).succAbove (b' a) = b (i.succAbove a) :=
        vacuumPlanar_removedSlot_succAbove b.toEmbedding i a
      have hwa a : (w j).succAbove (w' a) = w (j.succAbove a) :=
        vacuumPlanar_removedSlot_succAbove w.toEmbedding j a
      obtain ⟨h',hb,hw,B,W,hB,hW,hSign⟩ := ih b' w' h
      refine ⟨⟨b i,w j,h'⟩, ?_, ?_, ?_⟩
      · simp only [contractionHistoryBlack, hb, List.map_cons, List.map_map, List.cons.injEq, true_and]
        exact List.map_congr_left fun a _ => hba a
      · simp only [contractionHistoryWhite, hw, List.map_cons, List.map_map, List.cons.injEq, true_and]
        exact List.map_congr_left fun a _ => hwa a
      let e := finCongr (Nat.succ_sub_succ_eq_sub q r)
      refine ⟨e.symm.permCongr B, e.symm.permCongr W, ?_, ?_, ?_⟩
      · intro a
        change b (i.succAbove (contractionResidualBlack h (e a))) =
          (b i).succAbove (contractionResidualBlack h' (e (e.symm (B (e a)))))
        rw [e.apply_symm_apply, ← hba, hB]
      · intro a
        change w (j.succAbove (contractionResidualWhite h (e a))) =
          (w j).succAbove (contractionResidualWhite h' (e (e.symm (W (e a)))))
        rw [e.apply_symm_apply, ← hwa, hW]
      · simp only [contractionHistorySign, Equiv.Perm.sign_permCongr]
        rw [mul_assoc, mul_assoc ((-1 : ℤˣ) ^ (i.val + j.val)), ← mul_assoc (contractionHistorySign h), hSign]
        rw [sign_eq_deleted_sign b i b' hba, sign_eq_deleted_sign w j w' hwa]
        have hPow :
            (-1 : ℤˣ) ^ (i.val + (b i).val) * (-1) ^ (j.val + (w j).val) *
              (-1) ^ ((b i).val + (w j).val) = (-1) ^ (i.val + j.val) := by
          rw [← pow_add, ← pow_add, show i.val + (b i).val + (j.val + (w j).val) +
            ((b i).val + (w j).val) = (i.val + j.val) + 2 * ((b i).val + (w j).val) by omega,
            pow_add, pow_mul]
          simp
        rw [← hPow]
        ac_rfl

/-- A signed planar ultraviolet tree contraction under compatible
relabelings of its two colour lists. The two full permutation signs
are the only change. The tree, its selected entries, and the
interpolation cube and its orientation all stay fixed. -/
theorem physicalT3_nativeUVHistory_signed_reindex
    {q : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Equiv.Perm (Fin q)) (vb vw : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length) :
    ∃ h' : ContractionHistory q S.toList.length,
      contractionHistoryBlack h' = (contractionHistoryBlack h).map b ∧
      contractionHistoryWhite h' = (contractionHistoryWhite h).map w ∧
      (ContractionHistoryCompatible S.toList (vb ∘ b) (vw ∘ w) h ↔
        ContractionHistoryCompatible S.toList vb vw h') ∧
      ((contractionHistorySign h : ℂ) * contractionCovarianceProduct (C.submatrix b w) h) *
        outerResidualIntegral S (vb ∘ b) (vw ∘ w) h (C.submatrix b w) =
      ((Equiv.Perm.sign b : ℂ) * (Equiv.Perm.sign w : ℂ)) *
        (((contractionHistorySign h' : ℂ) * contractionCovarianceProduct C h') *
          outerResidualIntegral S vb vw h' C) := by
  obtain ⟨h', hb, hw, B, W, hB, hW, hSign⟩ := physicalT3_nativeUVHistory_reindex_sign b w h
  refine ⟨h', hb, hw, ?_, ?_⟩
  · simp only [jetKernelOneStep_history_compatible_slots, hb, hw, List.zipWith_map, Function.comp_def]
  · have hSelected : contractionCovarianceProduct (C.submatrix b w) h =
        contractionCovarianceProduct C h' := by
      simp only [jetKernelOneStep_history_covariance_slots, hb, hw, List.zipWith_map, Matrix.submatrix_apply]
    let σ := B.symm.trans W
    let A t := wickResidualMatrix S vb vw C t h'
    have hA (t : S → ℝ) : wickResidualMatrix S (vb ∘ b) (vw ∘ w) (C.submatrix b w) t h =
        ((A t).submatrix id σ).submatrix B B := by
      ext i j
      simp only [A, Matrix.submatrix_apply, wickResidualMatrix, Function.comp_apply, hB, hW, id_eq,
        σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    have hdet (t : S → ℝ) : (wickResidualMatrix S (vb ∘ b) (vw ∘ w) (C.submatrix b w) t h).det =
        (Equiv.Perm.sign σ : ℂ) * (A t).det := by
      rw [hA, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
    have hSigns : (contractionHistorySign h : ℂ) * (Equiv.Perm.sign σ : ℂ) =
        (Equiv.Perm.sign b : ℂ) * (Equiv.Perm.sign w : ℂ) * (contractionHistorySign h' : ℂ) := by
      have hCast := congrArg (fun k : ℤˣ => ((k : ℤ) : ℂ)) hSign
      push_cast at hCast
      rw [show Equiv.Perm.sign σ = Equiv.Perm.sign W * Equiv.Perm.sign B by
        simp [σ, Equiv.Perm.sign_trans]]
      push_cast
      linear_combination hCast
    have hIntegral : outerResidualIntegral S (vb ∘ b) (vw ∘ w) h (C.submatrix b w) =
        (Equiv.Perm.sign σ : ℂ) * outerResidualIntegral S vb vw h' C := by
      unfold outerResidualIntegral
      simp_rw [hdet]
      rw [MeasureTheory.integral_const_mul]
    rw [hSelected, hIntegral]
    linear_combination hSigns * contractionCovarianceProduct C h' *
      outerResidualIntegral S vb vw h' C

end TiltedIsing.Impl.RG.Packet3
