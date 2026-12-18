-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMovedHistory
import Mathlib.Tactic

/-! # Centering the marked bilinear in an integrated BBF history -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The selected lines times the interpolation integral for a single history.
The occurrence labels and forest are fixed when the marked sites are moved. -/
@[expose] noncomputable def sourceShellHistoryValue
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  contractionCovarianceProduct C h *
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), (wickResidualMatrix S b w C t h).det

/-- The cost of replacing one selected line. The other factors use the
original covariance and the residual Gram weight is accounted for separately. -/
@[expose] noncomputable def sourceShellHistoryLineDifference
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin r) : ℝ :=
  ‖C' (jetKernelOneStepHistoryBlackEmbedding h e) (jetKernelOneStepHistoryWhiteEmbedding h e) -
    C (jetKernelOneStepHistoryBlackEmbedding h e) (jetKernelOneStepHistoryWhiteEmbedding h e)‖ *
    ∏ f ∈ Finset.univ.erase e, ‖C (jetKernelOneStepHistoryBlackEmbedding h f)
      (jetKernelOneStepHistoryWhiteEmbedding h f)‖

/-- A moved occurrence costs a sum of selected-line differences or the
residual displacement times the unmodified selected product. This budget
keeps the physical pairings after any previous move (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceShellHistoryMoveBudget
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (selected : Finset (Fin r)) (gram displacement : ℝ) : ℝ :=
  (∑ e ∈ selected, sourceShellHistoryLineDifference h C C' e) * gram +
    ‖contractionCovarianceProduct C h‖ * (displacement * gram)

private theorem sourceShellHistoryLineDifference_nonneg
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin r) : 0 ≤ sourceShellHistoryLineDifference h C C' e :=
  mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private theorem sourceShellHistoryMoveBudget_selected_le
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    {selected : Finset (Fin r)} {e : Fin r} (he : e ∈ selected)
    {gram displacement : ℝ} (hg : 0 ≤ gram) (hd : 0 ≤ displacement) :
    sourceShellHistoryLineDifference h C C' e * gram ≤
      sourceShellHistoryMoveBudget h C C' selected gram displacement := by
  unfold sourceShellHistoryMoveBudget
  exact (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (fun f _ => sourceShellHistoryLineDifference_nonneg h C C' f) he) hg).trans
      (le_add_of_nonneg_right (by positivity))

private theorem sourceShellHistoryMoveBudget_residual_le
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (selected : Finset (Fin r)) {gram : ℝ} (hg : 0 ≤ gram) (displacement : ℝ) :
    ‖contractionCovarianceProduct C h‖ * (displacement * gram) ≤
      sourceShellHistoryMoveBudget h C C' selected gram displacement := by
  unfold sourceShellHistoryMoveBudget
  exact le_add_of_nonneg_left (mul_nonneg
    (Finset.sum_nonneg fun e _ => sourceShellHistoryLineDifference_nonneg h C C' e) hg)

/-- Center both legs of one marked bilinear in a fixed history. Each leg
either displaces one contracted occurrence or contributes to the retained
Fourier phase. The bound uses the black move at the original configuration,
the white move after the black move, and the original Gram budget for the
phase difference. A retained leg leaves its covariance array unchanged. -/
theorem norm_sourceShellHistory_centered_le_of_moves
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (C midpoint centered : Matrix (Fin q) (Fin q) ℂ) (phase : ℂ)
    {B₀ B₁ B₂ : ℝ}
    (hgram : ‖sourceShellHistoryValue S b w h C‖ ≤ B₀)
    (hblack : ‖sourceShellHistoryValue S b w h midpoint - sourceShellHistoryValue S b w h C‖ ≤ B₁)
    (hwhite : ‖sourceShellHistoryValue S b w h centered -
      sourceShellHistoryValue S b w h midpoint‖ ≤ B₂) :
    ‖phase * sourceShellHistoryValue S b w h C - sourceShellHistoryValue S b w h centered‖ ≤
      ‖phase - 1‖ * B₀ + B₁ + B₂ := by
  let v₀ := sourceShellHistoryValue S b w h C
  let v₁ := sourceShellHistoryValue S b w h midpoint
  let v₂ := sourceShellHistoryValue S b w h centered
  change ‖phase * v₀ - v₂‖ ≤ _
  rw [show phase * v₀ - v₂ = (phase - 1) * v₀ + (v₀ - v₁) + (v₁ - v₂) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hgram (norm_nonneg _))
      (by rw [norm_sub_rev]; exact hblack)))
    (by rw [norm_sub_rev]; exact hwhite))

/-- For the physical covariance, the unshifted history has exactly the
selected product and residual Gram budget. -/
theorem norm_sourceShellHistoryValue_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q S.toList.length) :
    letI := G.normedGroup
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    ‖sourceShellHistoryValue S b w h C‖ ≤
      ‖contractionCovarianceProduct C h‖ * firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h := by
  let := G.normedGroup
  let := G.innerSpace
  intro C
  rw [sourceShellHistoryValue, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hC : (fun k l => ⟪(G.left ∘ a) k, (G.right ∘ d) l⟫_ℂ) = C :=
    funext fun k => funext fun l => (G.gram (a k) (d l)).symm
  simpa only [hC] using firstTreeResidualIntegral_le S b w (G.left ∘ a) (G.right ∘ d) h

/-- Moving a contracted black occurrence is bounded by the explicit sum
of selected-line differences and one residual displacement. -/
theorem norm_sourceShellHistoryValue_sub_moveBlack_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q S.toList.length)
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic)
    (i : Fin q) (x : ℤ × ℤ) (hR : 0 ≤ R) :
    letI := G.normedGroup
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let C' : Matrix (Fin q) (Fin q) ℂ := C.updateRow i (fun l => g.value ((a i).1, x) (d l))
    ‖sourceShellHistoryValue S b w h C' - sourceShellHistoryValue S b w h C‖ ≤
      sourceShellHistoryMoveBudget h C C'
        (Finset.univ.filter fun e => jetKernelOneStepHistoryBlackEmbedding h e = i)
        (firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h)
        (R * ‖jetShellSite x - jetShellSite (a i).2‖) := by
  let := G.normedGroup
  intro C C'
  let F := Finset.univ.filter fun e => jetKernelOneStepHistoryBlackEmbedding h e = i
  let gram := firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h
  have hg : 0 ≤ gram := by unfold gram firstTreeResidualGramWeight; positivity
  have hr : 0 ≤ R * ‖jetShellSite x - jetShellSite (a i).2‖ :=
    mul_nonneg hR (norm_nonneg _)
  change _ ≤ sourceShellHistoryMoveBudget h C C' F gram _
  unfold sourceShellHistoryValue
  apply norm_sourceShellHistory_integral_sub_moveBlack_le_of_budgets G hG S b w a d h hac i x
  · intro e he
    have hm : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hb := sourceShellHistoryMoveBudget_selected_le h C C' hm hg hr
    simpa [sourceShellHistoryLineDifference, C', Matrix.updateRow_apply, he] using hb
  · intro _
    exact sourceShellHistoryMoveBudget_residual_le h C C' F hg _

/-- Moving a contracted white occurrence is bounded by the explicit sum
of selected-line differences and one residual displacement. -/
theorem norm_sourceShellHistoryValue_sub_moveWhite_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q S.toList.length)
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic)
    (i : Fin q) (x : ℤ × ℤ) (hR : 0 ≤ R) :
    letI := G.normedGroup
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let C' : Matrix (Fin q) (Fin q) ℂ := C.updateCol i (fun k => g.value (a k) ((d i).1, x))
    ‖sourceShellHistoryValue S b w h C' - sourceShellHistoryValue S b w h C‖ ≤
      sourceShellHistoryMoveBudget h C C'
        (Finset.univ.filter fun e => jetKernelOneStepHistoryWhiteEmbedding h e = i)
        (firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h)
        (R * ‖jetShellSite x - jetShellSite (d i).2‖) := by
  let := G.normedGroup
  intro C C'
  let F := Finset.univ.filter fun e => jetKernelOneStepHistoryWhiteEmbedding h e = i
  let gram := firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h
  have hg : 0 ≤ gram := by unfold gram firstTreeResidualGramWeight; positivity
  have hr : 0 ≤ R * ‖jetShellSite x - jetShellSite (d i).2‖ :=
    mul_nonneg hR (norm_nonneg _)
  change _ ≤ sourceShellHistoryMoveBudget h C C' F gram _
  unfold sourceShellHistoryValue
  apply norm_sourceShellHistory_integral_sub_moveWhite_le_of_budgets G hG S b w a d h hac i x
  · intro e he
    have hm : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hb := sourceShellHistoryMoveBudget_selected_le h C C' hm hg hr
    simpa [sourceShellHistoryLineDifference, C', Matrix.updateCol_apply, he] using hb
  · intro _
    exact sourceShellHistoryMoveBudget_residual_le h C C' F hg _

/-- Move the marked contracted occurrence to its source site, if that
leg is contracted. A retained leg has no entry in the covariance array. -/
@[expose] def sourceShellHistoryMoveSite {q : ℕ}
    (a : Fin q → JetLeg × (ℤ × ℤ)) (i : Option (Fin q)) (x : ℤ × ℤ) :
    Fin q → JetLeg × (ℤ × ℤ) :=
  i.elim a (fun k => Function.update a k ((a k).1, x))

/-- The physical cost of centering one integrated history. Contracted marked
legs use the successive covariance and Gram arrays, and retained legs enter
through the phase difference. -/
@[expose] noncomputable def sourceShellHistoryCenteredBudget
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {q r : ℕ} (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q r)
    (bi wi : Option (Fin q)) (x : ℤ × ℤ) (phase : ℂ) (R : ℝ) : ℝ :=
  letI := G.normedGroup
  let a' := sourceShellHistoryMoveSite a bi x
  let d' := sourceShellHistoryMoveSite d wi x
  let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
  let C₁ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a' k) (d l)
  let C₂ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a' k) (d' l)
  let gram := firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h
  let gram₁ := firstTreeResidualGramWeight (G.left ∘ a') (G.right ∘ d) h
  ‖phase - 1‖ * (‖contractionCovarianceProduct C h‖ * gram) +
    bi.elim 0 (fun i => sourceShellHistoryMoveBudget h C C₁
      (Finset.univ.filter fun e => jetKernelOneStepHistoryBlackEmbedding h e = i)
      gram (R * ‖jetShellSite x - jetShellSite (a i).2‖)) +
    wi.elim 0 (fun i => sourceShellHistoryMoveBudget h C₁ C₂
      (Finset.univ.filter fun e => jetKernelOneStepHistoryWhiteEmbedding h e = i)
      gram₁ (R * ‖jetShellSite x - jetShellSite (d i).2‖))

/-- The centered BBF history with the actual physical covariance arrays.
A contracted marked leg enters the corresponding move budget, and a retained
marked leg enters the relative Fourier phase. The white budget uses the
black sites after their move, including in its Gram vectors
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceShellHistory_centered_bilinear_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q S.toList.length)
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic)
    (bi wi : Option (Fin q)) (x : ℤ × ℤ) (phase : ℂ) (hR : 0 ≤ R) :
    let a' := sourceShellHistoryMoveSite a bi x
    let d' := sourceShellHistoryMoveSite d wi x
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let C₂ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a' k) (d' l)
    ‖phase * sourceShellHistoryValue S b w h C - sourceShellHistoryValue S b w h C₂‖ ≤
      sourceShellHistoryCenteredBudget G a d h bi wi x phase R := by
  let := G.normedGroup
  intro a' d' C C₂
  unfold sourceShellHistoryCenteredBudget
  dsimp only
  let C₁ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a' k) (d l)
  refine norm_sourceShellHistory_centered_le_of_moves S b w h C C₁ C₂ phase
    (norm_sourceShellHistoryValue_le G S b w a d h) ?_ ?_
  · cases bi with
    | none => simp [C₁, a', C, sourceShellHistoryMoveSite]
    | some i =>
      have hC₁ : C₁ = C.updateRow i (fun l => g.value ((a i).1, x) (d l)) := by
        ext k l
        change g.value (a' k) (d l) = C.updateRow i _ k l
        rw [Matrix.updateRow_apply]
        by_cases hk : k = i <;>
          simp [C, a', sourceShellHistoryMoveSite, hk]
      change _ ≤ sourceShellHistoryMoveBudget h C C₁ _ _ _
      rw [hC₁]
      exact norm_sourceShellHistoryValue_sub_moveBlack_le G hG S b w a d h hac i x hR
  · cases wi with
    | none => simp [C₂, d', C₁, sourceShellHistoryMoveSite]
    | some i =>
      have hC₂ : C₂ = C₁.updateCol i (fun k => g.value (a' k) ((d i).1, x)) := by
        ext k l
        change g.value (a' k) (d' l) = C₁.updateCol i _ k l
        rw [Matrix.updateCol_apply]
        by_cases hl : l = i <;>
          simp [C₁, d', sourceShellHistoryMoveSite, hl]
      change _ ≤ sourceShellHistoryMoveBudget h C₁ C₂ _ _ _
      rw [hC₂]
      exact norm_sourceShellHistoryValue_sub_moveWhite_le G hG S b w a' d h hac i x hR

end TiltedIsing.Impl.RG
