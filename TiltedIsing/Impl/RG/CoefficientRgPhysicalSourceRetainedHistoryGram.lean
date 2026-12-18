-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistorySum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryRows
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredGramBudget
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedCoordinates
import Mathlib.Tactic

/-! # The centered contraction multiplying the retained sampling row -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- A single contracted occurrence lies on at most one selected line.
The choice of that line depends on the Wick history and the occurrence
slot, and hence is independent of the configuration's lattice positions
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_exists_selectedMove
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (slot : Fin (q + q + n)) :
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    ∃ moved : Option {i : Fin (r + 1) // i ≠ root},
      ∀ i, moved = some i ↔ slot = b i ∨ slot = w i := by
  classical
  intro b w
  let E := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  have hb : Function.Injective b := fun _ _ he => E.injective
    ((jetKernelOneStepHistoryBlackEmbedding h.2.val).injective
      (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ he)))
  have hw : Function.Injective w := fun _ _ he => E.injective
    ((jetKernelOneStepHistoryWhiteEmbedding h.2.val).injective
      (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ he)))
  have hcross (i k) : b i ≠ w k := by
    intro he
    have hval := congrArg Fin.val he
    change (jetKernelOneStepHistoryBlackEmbedding h.2.val (E i)).val =
      q + (jetKernelOneStepHistoryWhiteEmbedding h.2.val (E k)).val at hval
    have := (jetKernelOneStepHistoryBlackEmbedding h.2.val (E i)).isLt
    omega
  by_cases hselected : ∃ i, slot = b i ∨ slot = w i
  · obtain ⟨i, hi⟩ := hselected
    refine ⟨some i, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · exact (Option.some.inj hk) ▸ hi
    · apply congrArg some
      rcases hi with hi | hi <;> rcases hk with hk | hk
      · exact hb (hi.symm.trans hk)
      · exact (hcross i k (hi.symm.trans hk)).elim
      · exact (hcross k i (hk.symm.trans hi)).elim
      · exact hw (hi.symm.trans hk)
  · refine ⟨none, fun i => ?_⟩
    constructor
    · intro he
      cases he
    · intro hi
      exact (hselected ⟨i, hi⟩).elim

/-- After moving the contracted marked occurrence to the source, the
fixed history has the translated selected product and the unchanged
jet-order Gram budget. The spatial engineering scale and the numerical
Gram scale can differ, as they do in rescaled jet coordinates (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_centeredValue_le_of_gram
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    {sGram : ℝ} (S : JetKernelTreeShellControl g κ sGram c₁ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (slot : Fin (q + q + n)) (hs : a.owner slot = root)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (source : ℤ × ℤ)
    (moved : Option {i : Fin (r + 1) // i ≠ root}) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let childBlack i := a.owner (b i) = i.val
    (∀ i, moved = some i ↔ slot = b i ∨ slot = w i) →
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    let z' := Function.update z slot ((z slot).1, source)
    let C : Matrix (Fin q) (Fin q) ℂ := fun k v =>
      g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
    (∀ i, moved = some i → P i = root) ∧
    (s ^ 2) ^ r * ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C‖ ≤
      (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) *
        sourceShellHistoryGramBudget sGram cΓ (z ∘ sourceBlackBlock q n)
          (z ∘ sourceWhiteBlock q n) h.2.val := by
  classical
  intro G P b w childBlack hselected l m z' C
  have hown (i : {i : Fin (r + 1) // i ≠ root}) :
      (a.owner (b i) = i.val ∧ a.owner (w i) = P i) ∨
      (a.owner (b i) = P i ∧ a.owner (w i) = i.val) :=
    jetKernelOneStep_parent_slot_owners a h root i
  have hblack (i : {i : Fin (r + 1) // i ≠ root}) (he : slot = b i) :
      P i = root ∧ ¬ childBlack i := by
    have hr : a.owner (b i) = root := he ▸ hs
    have hn : ¬ childBlack i := fun hc => i.property (hc.symm.trans hr)
    rcases hown i with ⟨hb, _⟩ | ⟨hb, _⟩
    · exact (hn hb).elim
    · exact ⟨hb.symm.trans hr, hn⟩
  have hwhite (i : {i : Fin (r + 1) // i ≠ root}) (he : slot = w i) :
      P i = root ∧ childBlack i := by
    have hr : a.owner (w i) = root := he ▸ hs
    rcases hown i with ⟨hb, hw⟩ | ⟨_, hw⟩
    · exact ⟨hw.symm.trans hr, hb⟩
    · exact (i.property (hw.symm.trans hr)).elim
  refine ⟨fun i hi => ((hselected i).mp hi).elim
    (fun he => (hblack i he).1) (fun he => (hwhite i he).1), ?_⟩
  have hl (i : {i : Fin (r + 1) // i ≠ root}) : z' (b i) = l i := by
    by_cases he : slot = b i
    · have hi := (hselected i).mpr (Or.inl he)
      have hn := (hblack i he).2
      simp only [l, z', he, Function.update_self, hi, true_and, hn, not_false_eq_true, ite_true]
    · have hn : ¬ (moved = some i ∧ ¬ childBlack i) := by
        rintro ⟨hi, hc⟩
        rcases (hselected i).mp hi with hb | hw
        · exact he hb
        · exact hc (hwhite i hw).2
      simp only [l, z', Function.update_of_ne (Ne.symm he), hn, ite_false, Prod.mk.eta]
  have hm (i : {i : Fin (r + 1) // i ≠ root}) : z' (w i) = m i := by
    by_cases he : slot = w i
    · have hi := (hselected i).mpr (Or.inr he)
      have hc := (hwhite i he).2
      simp only [m, z', he, Function.update_self, hi, true_and, hc, ite_true]
    · have hn : ¬ (moved = some i ∧ childBlack i) := by
        rintro ⟨hi, hc⟩
        rcases (hselected i).mp hi with hb | hw
        · exact (hblack i hb).2 hc
        · exact he hw
      simp only [m, z', Function.update_of_ne (Ne.symm he), hn, ite_false, Prod.mk.eta]
  have hprod := sourceShellHistoryCovarianceProduct_eq_parentProduct g a h root z' s
  change (s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖ =
    ∏ i, s ^ 2 * ‖g.value (z' (b i)) (z' (w i))‖ at hprod
  simp only [hl, hm] at hprod
  have hz (i : Fin (q + q + n)) : (z' i).1 = (z i).1 := by
    by_cases he : i = slot <;> simp [z', he]
  let := S.normedGroup
  let := S.innerSpace
  have hbound := norm_sourceShellHistoryValue_le S h.1.val a.blackVertex a.whiteVertex
    (z' ∘ sourceBlackBlock q n) (z' ∘ sourceWhiteBlock q n) h.2.val
  have hgram := S.residualGramWeight_le (z' ∘ sourceBlackBlock q n)
    (z' ∘ sourceWhiteBlock q n) h.2.val
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left hgram
    (norm_nonneg (contractionCovarianceProduct C h.2.val)))
  have hscaled := mul_le_mul_of_nonneg_left hbound' (pow_nonneg (sq_nonneg s) r)
  rw [← mul_assoc] at hscaled
  change _ ≤ ((s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖) *
    sourceShellHistoryGramBudget sGram cΓ (z' ∘ sourceBlackBlock q n)
      (z' ∘ sourceWhiteBlock q n) h.2.val at hscaled
  have hgram_eq : sourceShellHistoryGramBudget sGram cΓ (z' ∘ sourceBlackBlock q n)
      (z' ∘ sourceWhiteBlock q n) h.2.val =
      sourceShellHistoryGramBudget sGram cΓ (z ∘ sourceBlackBlock q n)
        (z ∘ sourceWhiteBlock q n) h.2.val := by
    simp only [sourceShellHistoryGramBudget, Function.comp_apply, hz]
  rwa [hprod, hgram_eq] at hscaled

/-- After moving the contracted marked occurrence to the source, the
fixed history has the translated selected product and the unchanged
jet-order Gram budget. The spatial engineering scale and the numerical
Gram scale can differ, as they do in rescaled jet coordinates (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_centeredValue_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (slot : Fin (q + q + n)) (hs : a.owner slot = root)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (source : ℤ × ℤ)
    (moved : Option {i : Fin (r + 1) // i ≠ root}) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let childBlack i := a.owner (b i) = i.val
    (∀ i, moved = some i ↔ slot = b i ∨ slot = w i) →
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    let z' := Function.update z slot ((z slot).1, source)
    let C : Matrix (Fin q) (Fin q) ℂ := fun k v =>
      g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
    (∀ i, moved = some i → P i = root) ∧
    (s ^ 2) ^ r * ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C‖ ≤
      (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) *
        sourceShellHistoryGramBudget s cΓ (z ∘ sourceBlackBlock q n)
          (z ∘ sourceWhiteBlock q n) h.2.val := by
  exact sourceRGRetainedHistory_centeredValue_le_of_gram
    (s := s) S a h root slot hs z source moved

end TiltedIsing.Impl.RG
