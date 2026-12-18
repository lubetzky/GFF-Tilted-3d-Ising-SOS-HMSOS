-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.JetKernelOneStepWickFormExpansion
import Mathlib.Tactic

/-! # Signed shell reindexing with independent incoming vertex coefficients -/

public section

open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed summand at one complete site-word tuple and its original
retained occurrence sets. -/
@[expose] noncomputable def finiteVolumeBBFVertexSelectionTerm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d j : ℕ} (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j)
    (t : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) : Algebra j :=
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let f := fun i => (t.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let y := fun i => finiteVolumeBBFSiteWordCoordinates Γ _ (t.1 i).2
  let coord := fun k => y (slot.symm k).1 (slot.symm k).2
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma t.2).map slot.toEmbedding)ᶜ
  (((r + 1).factorial : ℂ)⁻¹ * ∏ i, c i (t.1 i)) •
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h
        (b ∘ coord) (w ∘ coord) (v ∘ coord)
    else 0

/-- The actual finite order polynomial uses the same retained
subsets of the original complete site words as the chart. The fast
choices keep their signed BBF polynomials, including the empty wedge. -/
theorem finiteVolumeBBF_vertexOrder_eq_siteWordSelections
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {m d j r : ℕ} (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i p, ¬ Even (p.1.val + 2) → c i p = 0)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j) :
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let term := finiteVolumeBBFVertexSelectionTerm Γ c C b w v
    (∑ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      ((r + 1).factorial : ℂ)⁻¹ •
        let words := finiteVolumeBBFSiteWord ∘ p
        let family := firstTreeInputWordFamily words
        let label := firstTreeInputSlotLabel words
        (∏ i, c i (p i)) • finiteVolumeBBFWordPolynomial C family (black ∘ label)
          (b ∘ label) (w ∘ label) (v ∘ label)) =
      ∑ f : Fin (r + 1) → Fin (2 * d),
        ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))},
          ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
            ∑ b' : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
              ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                  (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b'},
                term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
                  ⟨f, ⟨e, S⟩, y.val⟩) := by
  intro black term
  rw [← finiteVolumeBBF_sum_siteWordSelections Γ d (r + 1) term]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  let f := fun i => (p i).1.val + 2
  let y := fun i => finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2
  by_cases he : ∀ i, Even (f i)
  · have hword : finiteVolumeBBFSiteWord (Γ := Γ) ∘ p = fun i => List.ofFn (y i) := by
      funext i
      exact ite_eq_left (he i)
    dsimp only
    rw [hword, finiteVolumeBBFWordPolynomial_ofFn C f he y black b w v, smul_smul]
    rw [finiteVolumeBBFWordPolynomial_eq_retained_sum C _ f (jetKernelOneStepInputEnum f),
      Finset.smul_sum]
    have hsplit := finiteVolumeBBF_sum_retained_color f
      (fun (_ : Unit) i (_ : Fin (f i)) => false)
      (fun S _ => term ⟨p, S⟩)
    simp only [Fintype.sum_unique, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsplit
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.smul_sum]
    rfl
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hp : (∏ j, c j (p j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hc i (p i) hi)
    simp [term, finiteVolumeBBFVertexSelectionTerm, hp]

/-- The signed choice on absolute coordinates, with the input word
normalizations already included in the coefficients. -/
@[expose] noncomputable def finiteVolumeBBFAbsoluteSelectionPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d j : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j)
    (f : Fin (r + 1) → Fin (2 * d)) {e : Fin (r + 1) → ℕ}
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (color : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) : Algebra j :=
  let slot := jetKernelOneStepInputEnum (fun i => (f i).val + 2)
  let coord := fun k => y (slot.symm k).1 (slot.symm k).2
  let role := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (color i j))
  (((r + 1).factorial : ℂ)⁻¹ *
    ∏ i, c i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩) •
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => (f i).val + 2))
        role h (b ∘ coord) (w ∘ coord) (v ∘ coord)
    else 0

/-- Reindex one complete word and its retained subsets on their actual
colour fiber. The covariance and exterior signs stay attached to the same
occurrences under this change of coordinates. -/
theorem finiteVolumeBBFVertexSelectionTerm_eq_absolute
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d j : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j)
    (f : Fin (r + 1) → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (color : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hcolor : (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color) :
    finiteVolumeBBFVertexSelectionTerm Γ c C b w v
      ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩) =
      finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w v f S color y := by
  rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply]
  dsimp only [finiteVolumeBBFVertexSelectionTerm, finiteVolumeBBFAbsoluteSelectionPolynomial]
  simp only [show ∀ i j, finiteVolumeBBFSiteWordCoordinates Γ (f i).val
    ((finiteVolumeBBFSiteWordCoordinates Γ (f i).val).symm (y i)) j = y i j from
      fun i j => congrFun ((finiteVolumeBBFSiteWordCoordinates Γ (f i).val).apply_symm_apply _) j]
  have hr := finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)
  dsimp only at hr
  rw [finiteVolumeBBF_inputRole_eq_of_color S (fun i j => (y i j).1) color
    (fun i j => congrFun (congrFun hcolor i) j)] at hr
  simp only [Function.comp_def, hr]

end TiltedIsing.Impl.RG
