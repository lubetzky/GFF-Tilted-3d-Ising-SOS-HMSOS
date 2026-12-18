-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryOrdinaryBudget
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySelectedBudget
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryMarkedSlots
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredGramBudget
import Mathlib.Tactic

/-! # Summation of one centered physical Wick history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The selected black part of an area-scaled centered history. The residual
part is included in the ordinary-row estimate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceShellHistorySelectedBlackCost
    {q r : ℕ} (h : ContractionHistory q r) (C C₁ : Matrix (Fin q) (Fin q) ℂ)
    (black : Option (Fin q)) : ℝ :=
  ∑ e : Fin r, if black = some (jetKernelOneStepHistoryBlackEmbedding h e)
    then sourceShellHistoryLineDifference h C C₁ e else 0

/-- The selected white part uses the covariance after the black update
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceShellHistorySelectedWhiteCost
    {q r : ℕ} (h : ContractionHistory q r) (C₁ C₂ : Matrix (Fin q) (Fin q) ℂ)
    (white : Option (Fin q)) : ℝ :=
  ∑ e : Fin r, if white = some (jetKernelOneStepHistoryWhiteEmbedding h e)
    then sourceShellHistoryLineDifference h C₁ C₂ e else 0

private theorem selectedCost_eq {q r : ℕ} (e : Fin r ↪ Fin q)
    (F : Fin r → ℝ) (v : Fin r) :
    (∑ i : Fin r, if some (e v) = some (e i) then F i else 0) = F v := by
  simp [e.injective.eq_iff]

/-- The centered fixed-history budget is a common Gram factor times
the three ordinary costs and the two selected costs. Retained occurrences
carry no residual charge, so they can be majorized by either nonnegative
displacement allowance (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryCenteredBudget_le_selected_add_residual
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    {q r : ℕ} (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q r)
    (black white : Option (Fin q)) (x : ℤ × ℤ) (phase : ℂ)
    {R mb mw : ℝ} (hR : 0 ≤ R) (hmb : 0 ≤ mb) (hmw : 0 ≤ mw)
    (hb : ∀ i, black = some i → ‖jetShellSite x - jetShellSite (a i).2‖ ≤ mb)
    (hw : ∀ j, white = some j → ‖jetShellSite x - jetShellSite (d j).2‖ ≤ mw) :
    let a' := sourceShellHistoryMoveSite a black x
    let d' := sourceShellHistoryMoveSite d white x
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (a i) (d j)
    let C₁ : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (a' i) (d j)
    let C₂ : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (a' i) (d' j)
    sourceShellHistoryCenteredBudget S a d h black white x phase R ≤
      ((‖phase - 1‖ + R * mb) * ‖contractionCovarianceProduct C h‖ +
        (R * mw) * ‖contractionCovarianceProduct C₁ h‖ +
        sourceShellHistorySelectedBlackCost h C C₁ black +
        sourceShellHistorySelectedWhiteCost h C₁ C₂ white) *
      sourceShellHistoryGramBudget s cΓ a d h := by
  classical
  intro a' d' C C₁ C₂
  have hGram : 0 ≤ sourceShellHistoryGramBudget s cΓ a d h := by
    unfold sourceShellHistoryGramBudget
    have := S.scale_pos
    have := S.gram_pos
    positivity
  refine (sourceShellHistoryCenteredBudget_le_gramBudget S a d h black white x phase hR).trans ?_
  apply mul_le_mul_of_nonneg_right _ hGram
  have hleft :
      black.elim 0 (fun i => sourceShellHistoryMoveBudget h C C₁
        (Finset.univ.filter fun e => jetKernelOneStepHistoryBlackEmbedding h e = i)
        1 (R * ‖jetShellSite x - jetShellSite (a i).2‖)) ≤
      (R * mb) * ‖contractionCovarianceProduct C h‖ +
        sourceShellHistorySelectedBlackCost h C C₁ black := by
    cases black with
    | none => simpa [sourceShellHistorySelectedBlackCost] using
        mul_nonneg (mul_nonneg hR hmb) (norm_nonneg (contractionCovarianceProduct C h))
    | some i =>
      simp only [Option.elim_some, sourceShellHistoryMoveBudget, mul_one,
        sourceShellHistorySelectedBlackCost, Option.some.injEq,
        Finset.sum_filter, eq_comm (a := i)]
      rw [add_comm, mul_comm (R * mb)]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb i rfl) hR) (norm_nonneg _)) _
  have hright :
      white.elim 0 (fun i => sourceShellHistoryMoveBudget h C₁ C₂
        (Finset.univ.filter fun e => jetKernelOneStepHistoryWhiteEmbedding h e = i)
        1 (R * ‖jetShellSite x - jetShellSite (d i).2‖)) ≤
      (R * mw) * ‖contractionCovarianceProduct C₁ h‖ +
        sourceShellHistorySelectedWhiteCost h C₁ C₂ white := by
    cases white with
    | none => simpa [sourceShellHistorySelectedWhiteCost] using
        mul_nonneg (mul_nonneg hR hmw) (norm_nonneg (contractionCovarianceProduct C₁ h))
    | some i =>
      simp only [Option.elim_some, sourceShellHistoryMoveBudget, mul_one,
        sourceShellHistorySelectedWhiteCost, Option.some.injEq,
        Finset.sum_filter, eq_comm (a := i)]
      rw [add_comm, mul_comm (R * mw)]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw i rfl) hR) (norm_nonneg _)) _
  calc
    _ ≤ ‖phase - 1‖ * ‖contractionCovarianceProduct C h‖ +
      ((R * mb) * ‖contractionCovarianceProduct C h‖ +
        sourceShellHistorySelectedBlackCost h C C₁ black) +
      ((R * mw) * ‖contractionCovarianceProduct C₁ h‖ +
        sourceShellHistorySelectedWhiteCost h C₁ C₂ white) :=
      add_le_add (add_le_add_right hleft _) hright
    _ = _ := by ring

/-- The selected black cost is summable in the full rooted configurations.
If the black mark is retained or residual, this cost vanishes
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedBlackCost_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i : Fin (a.words root).length) (source : ℤ × ℤ) :
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) true u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let P : Matrix (Fin q) (Fin q) ℂ := fun f t =>
          g.value (z (sourceBlackBlock q n f)) (z (sourceWhiteBlock q n t))
        let Q : Matrix (Fin q) (Fin q) ℂ := fun f t =>
          g.value (sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black source f)
            (z (sourceWhiteBlock q n t))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * sourceShellHistorySelectedBlackCost h.2.val P Q black) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤ (2 / b ^ 2) * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
  classical
  intro Y X hrow K N A M hK hA hM hSum F
  let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
  let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  rcases sourceRGMarkedBlack_exists_parent_or_unselected a h root black with
    ⟨v, hv⟩ | hn
  · have hslot : (a.words root).get i = jetKernelOneStepParentBlackSlot a h root v :=
      ((sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp hv).symm
    have huse := sourceRGSelectedHistory_spatialSum_of_markedMoment S hC hb
      a h root pivot v source i true (by simpa using hslot) (fun y => hrow y v _)
      K N hK hA hM hSum
    have hcongr {f : ((j : Fin (r + 1)) → Y j) × X → ℝ}
        (hf : Summable f ∧ (∑' yx, f yx) ≤ (2 / b ^ 2) * (∏ j, N j) *
          ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s))
        (heq : ∀ yx, F yx = f yx) : Summable F ∧ (∑' yx, F yx) ≤
          (2 / b ^ 2) * (∏ j, N j) * ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
      rwa [funext heq]
    refine hcongr huse ?_
    intro yx
    dsimp only [F]
    simp only [show sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i) =
        some (jetKernelOneStepHistoryBlackEmbedding h.2.val (e v)) from hv,
      sourceShellHistorySelectedBlackCost, selectedCost_eq,
      sourceShellHistory_moveBlack_eq_updateRow, ite_true, Function.comp_apply]
    rfl
  · have hF : F = fun _ => 0 := by
      funext yx
      have hz (P Q : Matrix (Fin q) (Fin q) ℂ) :
          sourceShellHistorySelectedBlackCost h.2.val P Q black = 0 := by
        unfold sourceShellHistorySelectedBlackCost
        simp only [ite_eq_right (hn _), Finset.sum_const_zero]
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm yx).val
      let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
      calc
        _ = W * ((s ^ 2) ^ r * 0) * ∏ j, K j (yx.1 j) :=
          congrArg (fun t : ℝ => W * ((s ^ 2) ^ r * t) * ∏ j, K j (yx.1 j)) (hz _ _)
        _ = _ := by simp
    rw [hF]
    refine ⟨summable_zero, ?_⟩
    rw [tsum_zero]
    have hN (j : Fin (r + 1)) : 0 ≤ N j := by
      by_cases hj : j = root
      · subst j
        exact (tsum_nonneg fun y => mul_nonneg (hK root y) (Real.exp_nonneg _)).trans hSum
      · exact (tsum_nonneg fun y => mul_nonneg (hK j y) (Real.exp_nonneg _)).trans (hA j hj).2
    exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hN j))
      (Finset.prod_nonneg fun _ _ =>
        mul_nonneg (S.line_pos.le.trans (le_max_right _ _)) S.scale_pos.le)

/-- The selected white cost after the black update is summable in the full
rooted configurations. A residual black mark leaves this cost unchanged
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedWhiteCost_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) :
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) false u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
        let a' := sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black source
        let d := z ∘ sourceWhiteBlock q n
        let d' := sourceShellHistoryMoveSite d white source
        let P : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (a' f) (d t)
        let Q : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (a' f) (d' t)
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * sourceShellHistorySelectedWhiteCost h.2.val P Q white) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤ (2 / b ^ 2) * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
  classical
  intro Y X hrow K N A M hK hA hM hSum F
  let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
  let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
  by_cases hselected : ∃ v, white = some (jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v))
  · obtain ⟨v, hv⟩ := hselected
    have hslot : (a.words root).get l = jetKernelOneStepParentWhiteSlot a h root v :=
      ((sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp hv).symm
    have hcongr {f : ((j : Fin (r + 1)) → Y j) × X → ℝ}
        (hf : Summable f ∧ (∑' yx, f yx) ≤ (2 / b ^ 2) * (∏ j, N j) *
          ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s))
        (heq : ∀ yx, F yx = f yx) : Summable F ∧ (∑' yx, F yx) ≤
          (2 / b ^ 2) * (∏ j, N j) * ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
      rwa [funext heq]
    rcases sourceRGMarkedBlack_exists_parent_or_unselected a h root black with
      ⟨moved, hm⟩ | hn
    · have howner : a.owner (jetKernelOneStepParentBlackSlot a h root moved) = root :=
        sourceRGMarkedBlock_owner a (sourceBlackBlock q n) root i hm
      have hmark : (a.words root).get i = jetKernelOneStepParentBlackSlot a h root moved :=
        ((sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp hm).symm
      have huse := sourceRGSelectedHistory_afterSelectedMove_spatialSum_of_markedMoment
        S hC hb a h root pivot v moved source l howner hslot (fun y => hrow y v _)
        K N hK hA hM hSum
      refine hcongr huse ?_
      intro yx
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm yx).val
      have hz := sourceRGMoveOccurrence_comp_block (sourceBlackBlock q n) z
        ((a.words root).get i) source
      rw [hmark] at hz
      have hz' :
          Function.update z (jetKernelOneStepParentBlackSlot a h root moved)
            ((z (jetKernelOneStepParentBlackSlot a h root moved)).1, source) ∘ sourceBlackBlock q n =
          sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black source := by
        simpa only [← hmark, black] using hz
      change F yx = _
      dsimp only [F]
      simp only [show sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l) =
          some (jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v)) from hv,
        sourceShellHistorySelectedWhiteCost, selectedCost_eq,
        sourceShellHistory_moveWhite_eq_updateCol]
      rw [← hz']
      rfl
    · have huse := sourceRGSelectedHistory_spatialSum_of_markedMoment S hC hb
        a h root pivot v source l false (by simpa using hslot) (fun y => hrow y v _)
        K N hK hA hM hSum
      refine hcongr huse ?_
      intro yx
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm yx).val
      have hz := sourceShellHistoryLineDifference_white_after_unselectedBlack g h.2.val
        (z ∘ sourceBlackBlock q n) (z ∘ sourceWhiteBlock q n)
        black source (e v) hn
      dsimp only [F]
      simp only [show sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l) =
          some (jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v)) from hv,
        sourceShellHistorySelectedWhiteCost, selectedCost_eq,
        sourceShellHistory_moveWhite_eq_updateCol]
      let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
      exact congrArg (fun t : ℝ => W * ((s ^ 2) ^ r * t) * ∏ j, K j (yx.1 j)) hz
  · have hn (f : Fin h.1.val.toList.length) :
        white ≠ some (jetKernelOneStepHistoryWhiteEmbedding h.2.val f) :=
      fun hf => hselected ⟨e.symm f, by simpa only [Equiv.apply_symm_apply] using hf⟩
    have hF : F = fun _ => 0 := by
      funext yx
      have hz (P Q : Matrix (Fin q) (Fin q) ℂ) :
          sourceShellHistorySelectedWhiteCost h.2.val P Q white = 0 := by
        unfold sourceShellHistorySelectedWhiteCost
        simp only [ite_eq_right (hn _), Finset.sum_const_zero]
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm yx).val
      let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
      calc
        _ = W * ((s ^ 2) ^ r * 0) * ∏ j, K j (yx.1 j) :=
          congrArg (fun t : ℝ => W * ((s ^ 2) ^ r * t) * ∏ j, K j (yx.1 j)) (hz _ _)
        _ = _ := by simp
    rw [hF]
    refine ⟨summable_zero, ?_⟩
    rw [tsum_zero]
    have hN (j : Fin (r + 1)) : 0 ≤ N j := by
      by_cases hj : j = root
      · subst j
        exact (tsum_nonneg fun y => mul_nonneg (hK root y) (Real.exp_nonneg _)).trans hSum
      · exact (tsum_nonneg fun y => mul_nonneg (hK j y) (Real.exp_nonneg _)).trans (hA j hj).2
    exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hN j))
      (Finset.prod_nonneg fun _ _ =>
        mul_nonneg (S.line_pos.le.trans (le_max_right _ _)) S.scale_pos.le)

end TiltedIsing.Impl.RG
