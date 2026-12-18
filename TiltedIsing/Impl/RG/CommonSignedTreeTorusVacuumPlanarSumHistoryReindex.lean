-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import Mathlib.Tactic

/-! # Reindexing the marked slots without changing the forest -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem vacuumPlanar_exists_removedSlot {n : ℕ}
    (p : Fin (n+1) ↪ Fin (n+1)) (i : Fin (n+1)) (j : Fin n) :
    ∃ k : Fin n, (p i).succAbove k = p (i.succAbove j) := by
  have h (l : Fin (n+1)) (he : p (i.succAbove j) = l) : ∃ k : Fin n, (p i).succAbove k = l := by
    refine Fin.succAboveCases (p i) ?_ (fun k _ => ⟨k,rfl⟩) l he
    intro he
    exact (Fin.succAbove_ne i j (p.injective he)).elim
  exact h _ rfl

private noncomputable def vacuumPlanar_removedSlot {n : ℕ}
    (p : Fin (n+1) ↪ Fin (n+1)) (i : Fin (n+1)) : Fin n ↪ Fin n where
  toFun j := (vacuumPlanar_exists_removedSlot p i j).choose
  inj' j k h := by
    have he : p (i.succAbove j) = p (i.succAbove k) := calc
      _ = (p i).succAbove (vacuumPlanar_exists_removedSlot p i j).choose :=
        (vacuumPlanar_exists_removedSlot p i j).choose_spec.symm
      _ = (p i).succAbove (vacuumPlanar_exists_removedSlot p i k).choose := congrArg _ h
      _ = _ := (vacuumPlanar_exists_removedSlot p i k).choose_spec
    exact Fin.succAbove_right_injective (p.injective he)

private theorem vacuumPlanar_removedSlot_succAbove {n : ℕ}
    (p : Fin (n+1) ↪ Fin (n+1)) (i : Fin (n+1)) (j : Fin n) :
    (p i).succAbove (vacuumPlanar_removedSlot p i j) = p (i.succAbove j) :=
  (vacuumPlanar_exists_removedSlot p i j).choose_spec

/-- A change of the two complete colour enumerations carries the
ordered tree marks and the complementary minor to the same occurrences. -/
theorem vacuumPlanar_contractionHistory_exists_reindex_residual
    {q r : ℕ} (b w : Fin q ↪ Fin q) (h : ContractionHistory q r) :
    ∃ h' : ContractionHistory q r,
      contractionHistoryBlack h' = (contractionHistoryBlack h).map b ∧
      contractionHistoryWhite h' = (contractionHistoryWhite h).map w ∧
      ∃ B W : Equiv.Perm (Fin (q-r)),
        (∀ i, b (contractionResidualBlack h i) = contractionResidualBlack h' (B i)) ∧
        (∀ i, w (contractionResidualWhite h i) = contractionResidualWhite h' (W i)) := by
  induction r generalizing q with
  | zero =>
    let B := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨b.injective,rfl⟩)
    let W := Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨w.injective,rfl⟩)
    exact ⟨h,by simp [contractionHistoryBlack],by simp [contractionHistoryWhite],
      B,W,fun _ => rfl,fun _ => rfl⟩
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      obtain ⟨h',hb,hw,B,W,hB,hW⟩ := ih (vacuumPlanar_removedSlot b i) (vacuumPlanar_removedSlot w j) h
      refine ⟨⟨b i,w j,h'⟩,?_,?_,?_⟩
      · simp only [contractionHistoryBlack, hb, List.map_cons, List.map_map, List.cons.injEq, true_and]
        exact List.map_congr_left fun k _ => vacuumPlanar_removedSlot_succAbove b i k
      · simp only [contractionHistoryWhite, hw, List.map_cons, List.map_map, List.cons.injEq, true_and]
        exact List.map_congr_left fun k _ => vacuumPlanar_removedSlot_succAbove w j k
      · let e := finCongr (Nat.succ_sub_succ_eq_sub q r)
        refine ⟨e.trans (B.trans e.symm),e.trans (W.trans e.symm),fun k => ?_,fun k => ?_⟩
        · change b (i.succAbove (contractionResidualBlack h (e k))) =
            (b i).succAbove (contractionResidualBlack h' (e (e.symm (B (e k)))))
          rw [e.apply_symm_apply, ← vacuumPlanar_removedSlot_succAbove, hB]
        · change w (j.succAbove (contractionResidualWhite h (e k))) =
            (w j).succAbove (contractionResidualWhite h' (e (e.symm (W (e k)))))
          rw [e.apply_symm_apply, ← vacuumPlanar_removedSlot_succAbove, hW]

/-- The reindexing also retains the selected covariance product and
the compatibility test at every tree edge. -/
theorem vacuumPlanar_contractionHistory_reindex_compatible
    {q : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (es : List (ForestPair V))
    (b w : Fin q ↪ Fin q) (vb vw : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q es.length) :
    ∃ h' : ContractionHistory q es.length,
      contractionHistoryBlack h' = (contractionHistoryBlack h).map b ∧
      contractionHistoryWhite h' = (contractionHistoryWhite h).map w ∧
      (ContractionHistoryCompatible es (vb ∘ b) (vw ∘ w) h ↔
        ContractionHistoryCompatible es vb vw h') ∧
      contractionCovarianceProduct (C.submatrix b w) h = contractionCovarianceProduct C h' := by
  obtain ⟨h',hb,hw,_,_,_,_⟩ := vacuumPlanar_contractionHistory_exists_reindex_residual b w h
  refine ⟨h',hb,hw,?_,?_⟩
  · simp only [jetKernelOneStep_history_compatible_slots, hb, hw, List.zipWith_map, Function.comp_def]
  · simp only [jetKernelOneStep_history_covariance_slots, hb, hw, List.zipWith_map, Matrix.submatrix_apply]

/-- The fixed reindexing sign can be factored out of the entire
interpolated minor integral. This preserves the absolute cofactor
even if the integrand has cancellations on its cube. -/
theorem vacuumPlanar_outerResidualIntegral_norm_eq_of_reindex
    {q : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Fin q ↪ Fin q) (vb vw : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (h h' : ContractionHistory q S.toList.length)
    (B W : Equiv.Perm (Fin (q-S.toList.length)))
    (hB : ∀ i, b (contractionResidualBlack h i) = contractionResidualBlack h' (B i))
    (hW : ∀ i, w (contractionResidualWhite h i) = contractionResidualWhite h' (W i)) :
    ‖outerResidualIntegral S (vb ∘ b) (vw ∘ w) h (C.submatrix b w)‖ =
      ‖outerResidualIntegral S vb vw h' C‖ := by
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
  unfold outerResidualIntegral
  simp_rw [hdet]
  rw [MeasureTheory.integral_const_mul, norm_mul]
  have hs : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  rw [hs, one_mul]

end TiltedIsing.Impl.RG.Packet3

