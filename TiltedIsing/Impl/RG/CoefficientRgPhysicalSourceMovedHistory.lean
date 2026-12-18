-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceResidualDisplacement
import Mathlib.Tactic

/-! # A moved contracted leg in a physical BBF history -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The integrated physical history with one moved black occurrence. Its
budget is the selected line difference if the history uses that occurrence
as a tree line, and a Gram displacement if the occurrence is residual
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceShellHistory_integral_sub_moveBlack_le_of_budgets
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q S.toList.length)
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic)
    (i : Fin q) (x : ℤ × ℤ) (B : ℝ) :
    letI := G.normedGroup
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let moved (l : Fin q) := g.value ((a i).1, x) (d l)
    let C' := C.updateRow i moved
    (∀ e, jetKernelOneStepHistoryBlackEmbedding h e = i →
      ‖moved (jetKernelOneStepHistoryWhiteEmbedding h e) -
          C (jetKernelOneStepHistoryBlackEmbedding h e) (jetKernelOneStepHistoryWhiteEmbedding h e)‖ *
        (∏ f ∈ Finset.univ.erase e, ‖C (jetKernelOneStepHistoryBlackEmbedding h f)
          (jetKernelOneStepHistoryWhiteEmbedding h f)‖) *
        firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h ≤ B) →
    (i ∈ Set.range (contractionResidualBlack h) →
      ‖contractionCovarianceProduct C h‖ *
        ((R * ‖jetShellSite x - jetShellSite (a i).2‖) *
          firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h) ≤ B) →
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    ‖contractionCovarianceProduct C' h * (∫ t in cube, (wickResidualMatrix S b w C' t h).det) -
      contractionCovarianceProduct C h * (∫ t in cube, (wickResidualMatrix S b w C t h).det)‖ ≤ B := by
  let := G.normedGroup
  let := G.innerSpace
  intro C moved C' hSelected hResidual cube
  apply norm_sourceHistory_integral_sub_le_of_pointwise S b w C C' h hac B
  intro t
  rcases sourceHistoryBlack_mem_or_residual h i with hmem | ⟨e, he⟩
  · rw [List.mem_iff_get] at hmem
    obtain ⟨e, he⟩ := hmem
    let k := Fin.cast (contractionHistoryBlack_length h) e
    have hk : jetKernelOneStepHistoryBlackEmbedding h k = i := he
    have hbound := hSelected k hk
    have hstep := norm_sourceHistory_sub_updateRow_selected_le S b w (G.left ∘ a) (G.right ∘ d)
      t h k moved
    have hC : (fun j l => ⟪(G.left ∘ a) j, (G.right ∘ d) l⟫_ℂ) = C :=
      funext fun j => funext fun l => (G.gram (a j) (d l)).symm
    dsimp only at hstep
    rw [hC, hk] at hstep
    simp only [Function.comp_apply, ← G.gram] at hstep
    exact hstep.trans (by simpa only [hk, C] using hbound)
  · have hbound := hResidual ⟨e, he⟩
    have hstep := norm_sourceShellHistory_sub_residualBlack_le G hG S b w a d t h e x
    dsimp only at hstep
    simpa only [he, C', C, moved] using hstep.trans (by simpa only [he, C] using hbound)

/-- The integrated physical history with one moved white occurrence. Its
budget is the selected line difference if the history uses that occurrence
as a tree line, and a Gram displacement if the occurrence is residual
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceShellHistory_integral_sub_moveWhite_le_of_budgets
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q S.toList.length)
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic)
    (i : Fin q) (x : ℤ × ℤ) (B : ℝ) :
    letI := G.normedGroup
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let moved (l : Fin q) := g.value (a l) ((d i).1, x)
    let C' := C.updateCol i moved
    (∀ e, jetKernelOneStepHistoryWhiteEmbedding h e = i →
      ‖moved (jetKernelOneStepHistoryBlackEmbedding h e) -
          C (jetKernelOneStepHistoryBlackEmbedding h e) (jetKernelOneStepHistoryWhiteEmbedding h e)‖ *
        (∏ f ∈ Finset.univ.erase e, ‖C (jetKernelOneStepHistoryBlackEmbedding h f)
          (jetKernelOneStepHistoryWhiteEmbedding h f)‖) *
        firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h ≤ B) →
    (i ∈ Set.range (contractionResidualWhite h) →
      ‖contractionCovarianceProduct C h‖ *
        ((R * ‖jetShellSite x - jetShellSite (d i).2‖) *
          firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h) ≤ B) →
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    ‖contractionCovarianceProduct C' h * (∫ t in cube, (wickResidualMatrix S b w C' t h).det) -
      contractionCovarianceProduct C h * (∫ t in cube, (wickResidualMatrix S b w C t h).det)‖ ≤ B := by
  let := G.normedGroup
  let := G.innerSpace
  intro C moved C' hSelected hResidual cube
  apply norm_sourceHistory_integral_sub_le_of_pointwise S b w C C' h hac B
  intro t
  rcases sourceHistoryWhite_mem_or_residual h i with hmem | ⟨e, he⟩
  · rw [List.mem_iff_get] at hmem
    obtain ⟨e, he⟩ := hmem
    let k := Fin.cast (contractionHistoryWhite_length h) e
    have hk : jetKernelOneStepHistoryWhiteEmbedding h k = i := he
    have hbound := hSelected k hk
    have hstep := norm_sourceHistory_sub_updateCol_selected_le S b w (G.left ∘ a) (G.right ∘ d)
      t h k moved
    have hC : (fun j l => ⟪(G.left ∘ a) j, (G.right ∘ d) l⟫_ℂ) = C :=
      funext fun j => funext fun l => (G.gram (a j) (d l)).symm
    dsimp only at hstep
    rw [hC, hk] at hstep
    simp only [Function.comp_apply, ← G.gram] at hstep
    exact hstep.trans (by simpa only [hk, C] using hbound)
  · have hbound := hResidual ⟨e, he⟩
    have hstep := norm_sourceShellHistory_sub_residualWhite_le G hG S b w a d t h e x
    dsimp only at hstep
    simpa only [he, C', C, moved] using hstep.trans (by simpa only [he, C] using hbound)

end TiltedIsing.Impl.RG
