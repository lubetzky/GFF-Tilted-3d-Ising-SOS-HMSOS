-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySecondCost
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryWhiteAfterResidual
import Mathlib.Tactic

/-! # Marked slots in the selected rows of the physical history -/

public section

namespace TiltedIsing.Impl.RG

/-- A contracted slot obtained from a complete occurrence maps back to that
occurrence. The equality also identifies its owner in the Wick datum
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOccurrenceInBlock_eq_some_iff {q N : ℕ}
    (e : Fin q ↪ Fin N) (i : Fin N) (j : Fin q) :
    sourceRGOccurrenceInBlock e i = some j ↔ e j = i := by
  classical
  unfold sourceRGOccurrenceInBlock
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun hj => hj ▸ Classical.choose_spec h,
      fun hj => e.injective ((Classical.choose_spec h).trans hj.symm)⟩
  next h =>
    simp only [reduceCtorEq, false_iff]
    exact fun hj => h ⟨j, hj⟩

/-- The black contraction slot of the marked child belongs to that child
whenever the black mark is contracted (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedBlock_owner
    {V : Type*} [Fintype V] [LinearOrder V] {q N : ℕ} (a : GaussianOccurrenceFamily V N)
    (e : Fin q ↪ Fin N) (root : V) (slot : Fin (a.words root).length)
    {j : Fin q} (hj : sourceRGOccurrenceInBlock e ((a.words root).get slot) = some j) :
    a.owner (e j) = root := by
  rw [(sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp hj]
  exact a.support _ _ (List.get_mem _ _)

/-- The split into selected and residual black marks can be made using
parent edges. Moving a residual mark changes none of the selected rows
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedBlack_exists_parent_or_unselected
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (black : Option (Fin q)) :
    let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    (∃ v, black = some (jetKernelOneStepHistoryBlackEmbedding h.2.val (e v))) ∨
      (∀ f, black ≠ some (jetKernelOneStepHistoryBlackEmbedding h.2.val f)) := by
  classical
  intro e
  by_cases hb : ∃ v, black = some (jetKernelOneStepHistoryBlackEmbedding h.2.val (e v))
  · exact Or.inl hb
  · exact Or.inr fun f hf => hb ⟨e.symm f, by simpa only [Equiv.apply_symm_apply] using hf⟩

/-- Updating a contracted black mark gives the row update used in the
selected-line cost (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistory_moveBlack_eq_updateRow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {q : ℕ}
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (i : Fin q) (source : ℤ × ℤ) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    (fun k l => g.value (sourceShellHistoryMoveSite a (some i) source k) (d l)) =
      C.updateRow i
        (fun l => g.value ((a i).1, source) (d l)) := by
  intro C
  funext k l
  change _ = C.updateRow i (fun j => g.value ((a i).1, source) (d j)) k l
  rw [Matrix.updateRow_apply]
  by_cases hk : k = i <;> simp [C, sourceShellHistoryMoveSite, hk]

/-- Updating a contracted white mark gives the column update on the current
black array (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistory_moveWhite_eq_updateCol
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {q : ℕ}
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (i : Fin q) (source : ℤ × ℤ) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    (fun k l => g.value (a k) (sourceShellHistoryMoveSite d (some i) source l)) =
      C.updateCol i
        (fun k => g.value (a k) ((d i).1, source)) := by
  intro C
  funext k l
  change _ = C.updateCol i (fun j => g.value (a j) ((d i).1, source)) k l
  rw [Matrix.updateCol_apply]
  by_cases hl : l = i <;> simp [C, sourceShellHistoryMoveSite, hl]

end TiltedIsing.Impl.RG
