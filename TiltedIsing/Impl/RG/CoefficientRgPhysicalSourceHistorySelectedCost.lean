-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySelectedSum
import Mathlib.Tactic

/-! # Identifying the coefficient in a selected physical history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The area-scaled line difference in the physical BBF budget is exactly
the product summed by the selected-history spatial estimate. This
identifies the full uncentered product with the parent-edge order and
keeps the removed edge removed during reindexing (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryLineDifference_eq_parentProduct
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (v : {i : Fin (r + 1) // i ≠ root})
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (site : ℤ × ℤ)
    (black : Bool) (s : ℝ) :
    let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let i := jetKernelOneStepHistoryBlackEmbedding h.2.val (e v)
    let j := jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v)
    let A (k : Fin q) := z (Fin.castAdd n (Fin.castAdd q k))
    let B (k : Fin q) := z (Fin.castAdd n (Fin.natAdd q k))
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (A k) (B l)
    let C' := if black then C.updateRow i (fun l => g.value ((A i).1, site) (B l))
      else C.updateCol j (fun k => g.value (A k) ((B j).1, site))
    let l := z (b v)
    let m := z (w v)
    let l' := (l.1, if black then site else l.2)
    let m' := (m.1, if black then m.2 else site)
    (s ^ 2) ^ r * sourceShellHistoryLineDifference h.2.val C C' (e v) =
      (s ^ 2 * ‖g.value l' m' - g.value l m‖) *
        ∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (z (b i)) (z (w i))‖ := by
  classical
  intro e b w i j A B C C' l m l' m'
  let term k := ‖C (jetKernelOneStepHistoryBlackEmbedding h.2.val k)
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)‖
  have hmove : ‖C' i j - C i j‖ = ‖g.value l' m' - g.value l m‖ := by
    cases black
    · change ‖C.updateCol j (fun k => g.value (A k) ((B j).1, site)) i j - C i j‖ = _
      rw [Matrix.updateCol_self]
      rfl
    · change ‖C.updateRow i (fun l => g.value ((A i).1, site) (B l)) i j - C i j‖ = _
      rw [Matrix.updateRow_apply, ite_eq_left rfl]
      rfl
  have hrest : (∏ k ∈ Finset.univ.erase (e v), term k) =
      ∏ k ∈ Finset.univ.erase v, ‖g.value (z (b k)) (z (w k))‖ := by
    symm
    exact Finset.prod_equiv e (fun i => by simp) (fun _ _ => rfl)
  have hcard : Fintype.card {i : Fin (r + 1) // i ≠ root} = r := by
    rw [Fintype.card_subtype_compl (fun i : Fin (r + 1) => i = root)]
    simp
  have hcount : (Finset.univ.erase v).card + 1 = r := by
    rw [Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ, hcard]
  change (s ^ 2) ^ r * (‖C' i j - C i j‖ * (∏ k ∈ Finset.univ.erase (e v), term k)) = _
  have hp : (s ^ 2) ^ r = (s ^ 2) ^ (Finset.univ.erase v).card * s ^ 2 :=
    (congrArg (fun m : ℕ => (s ^ 2) ^ m) hcount.symm).trans (pow_succ _ _)
  rw [hmove, hrest, Finset.prod_mul_distrib, Finset.prod_const, hp]
  ring


/-- If the marked root already moved its leg on this line, the other
vertex's anchor difference is translated by the same amount. The ordinary
row bound is then unchanged under summation in that anchor difference.
This is the row used during the second marked-site move. -/
theorem sourceRGParentRow_moveParent_eq_shift
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (v : {i : Fin (r + 1) // i ≠ root}) (t d : ℤ × ℤ) (κ s : ℝ) :
    let bw := jetKernelOneStepParentEndpoints a h root pivot y v t
    let childBlack := decide (a.owner (jetKernelOneStepParentBlackSlot a h root v) = v.val)
    let l := (bw.1.1, if childBlack then bw.1.2 else bw.1.2 + d)
    let m := (bw.2.1, if childBlack then bw.2.2 + d else bw.2.2)
    s ^ 2 * (‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2)) =
      jetKernelOneStepParentRow a g.value κ s root pivot h y v (t - d) := by
  intro bw childBlack l m
  let lw := jetKernelOneStepRelativeOccurrence a pivot y (jetKernelOneStepParentBlackSlot a h root v)
  let mw := jetKernelOneStepRelativeOccurrence a pivot y (jetKernelOneStepParentWhiteSlot a h root v)
  have hbt (u : ℤ × ℤ) :
      jetKernelOneStepParentEndpoints a h root pivot y v u =
        ((lw.1, lw.2 + if childBlack then u else 0),
          (mw.1, mw.2 + if childBlack then 0 else u)) := by
    simp [jetKernelOneStepParentEndpoints, childBlack, lw, mw]
  have he :
      let ends := jetKernelOneStepParentEndpoints a h root pivot y v (t - d)
      l = (ends.1.1, ends.1.2 + d) ∧ m = (ends.2.1, ends.2.2 + d) := by
    dsimp only [l, m, bw]
    rw [hbt, hbt]
    by_cases hchild : childBlack = true <;> simp [hchild, add_assoc]
  let ends := jetKernelOneStepParentEndpoints a h root pivot y v (t - d)
  change l = (ends.1.1, ends.1.2 + d) ∧ m = (ends.2.1, ends.2.2 + d) at he
  rw [he.1, he.2]
  simp only [add_sub_add_right_eq_sub, g.translate]
  rfl

end TiltedIsing.Impl.RG
