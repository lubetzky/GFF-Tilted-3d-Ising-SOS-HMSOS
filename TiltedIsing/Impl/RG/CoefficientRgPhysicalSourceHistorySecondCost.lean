-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySecondSum
import Mathlib.Tactic

/-! # The second selected difference in the physical BBF array -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The selected white-line cost with the black slot already updated is
the same product bounded by the second selected spatial estimate
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryLineDifference_afterBlack_eq_parentProduct
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (v moved : {i : Fin (r + 1) // i ≠ root})
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (source : ℤ × ℤ) (s : ℝ) :
    let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let z₁ := Function.update z (b moved) ((z (b moved)).1, source)
    let j := jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v)
    let A (k : Fin q) := z₁ (Fin.castAdd n (Fin.castAdd q k))
    let B (k : Fin q) := z (Fin.castAdd n (Fin.natAdd q k))
    let C₁ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (A k) (B l)
    let C₂ := C₁.updateCol j (fun k => g.value (A k) ((B j).1, source))
    let l i := ((z (b i)).1, if i = moved then source else (z (b i)).2)
    let m i := z (w i)
    (s ^ 2) ^ r * sourceShellHistoryLineDifference h.2.val C₁ C₂ (e v) =
      (s ^ 2 * ‖g.value (l v) ((m v).1, source) - g.value (l v) (m v)‖) *
      ∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (l i) (m i)‖ := by
  intro e b w z₁ j A B C₁ C₂ l m
  have hb : Function.Injective b := by
    intro i k hik
    apply e.injective
    apply (jetKernelOneStepHistoryBlackEmbedding h.2.val).injective
    have hv : (b i).val = (b k).val := congrArg Fin.val hik
    exact Fin.ext hv
  have hwhite (k : Fin q) : z₁ (Fin.castAdd n (Fin.natAdd q k)) = B k := by
    have hn : Fin.castAdd n (Fin.natAdd q k) ≠ b moved := by
      intro he
      have hv := congrArg Fin.val he
      change q + k.val = (jetKernelOneStepHistoryBlackEmbedding h.2.val (e moved)).val at hv
      have hlt := (jetKernelOneStepHistoryBlackEmbedding h.2.val (e moved)).isLt
      omega
    exact Function.update_of_ne hn _ _
  have hl (i : {i : Fin (r + 1) // i ≠ root}) : z₁ (b i) = l i := by
    by_cases hi : i = moved
    · subst i
      simp only [z₁, Function.update_self, l, ite_true]
    · have hn : b i ≠ b moved := fun he => hi (hb he)
      simp only [z₁, Function.update_of_ne hn, l, ite_eq_right hi, Prod.mk.eta]
  have hw (i : {i : Fin (r + 1) // i ≠ root}) : z₁ (w i) = m i :=
    hwhite (jetKernelOneStepHistoryWhiteEmbedding h.2.val (e i))
  have hh := sourceShellHistoryLineDifference_eq_parentProduct g a h root v z₁ source false s
  dsimp only at hh
  simp only [hwhite, Bool.false_eq_true, ite_false, Prod.mk.eta] at hh
  change (s ^ 2) ^ r * sourceShellHistoryLineDifference h.2.val C₁ C₂ (e v) =
    (s ^ 2 * ‖g.value (z₁ (b v)) ((z₁ (w v)).1, source) -
      g.value (z₁ (b v)) (z₁ (w v))‖) *
    ∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (z₁ (b i)) (z₁ (w i))‖ at hh
  simpa only [hl, hw] using hh

end TiltedIsing.Impl.RG
