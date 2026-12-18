-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainProduct
import Mathlib.Tactic

/-! # Physical colour of the grouped labels of a supported chain assignment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- When moving and opposite-colour assignments obey the reciprocal
colour mask, the grouped contracted labels have their native colours. -/
theorem physicalT3_chainGroupedSlots_color {ι : Type*} (color : ι → Bool)
    {n : ℕ} (length : Fin 4 → ℕ) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (start : Fin 4 → ι) (path : (l : Fin 4) → PhysicalT3NeumannChain ι (length l))
    (h : ∀ l j, color (path l j).1 = !color (start l) ∧ color (path l j).2 = color (start l)) :
    let black := color ∘ start
    let value := physicalT3ChainSlotValue length black start path
    ∀ s c, color (value (physicalT3ChainGroupedSlots black edge (Fin.castAdd 4
      (if c then Fin.castAdd n (edge s) else Fin.natAdd n (edge s))))) = c := by
  intro black value s c
  rw [physicalT3_chainGroupedSlots_contracted, physicalT3ChainContractedSlot]
  obtain ⟨l,j⟩ := s
  change color (value (if c = black l then physicalT3ChainMovingSlot length black l j.castSucc
    else Sum.inr (⟨l,j⟩,c))) = c
  have hm (k : Fin (length l+1)) :
      color (value (physicalT3ChainMovingSlot length black l k)) = black l := by
    rw [show value (physicalT3ChainMovingSlot length black l k) =
      Fin.cons (α := fun _ => ι) (start l) (Prod.snd ∘ path l) k from
      physicalT3_chainSlotValue_moving length black start path l k]
    induction k using Fin.cases with
    | zero => rfl
    | succ k => simpa only [Fin.cons_succ, Function.comp_apply, black] using (h l k).2
  split_ifs with hc
  · exact (hm _).trans hc.symm
  · have hc' : (!black l) = c := by cases h₁ : black l <;> cases c <;> simp_all
    have hv : value (Sum.inr (⟨l,j⟩,c)) = (path l j).1 := by
      exact ite_eq_right hc
    rw [hv]
    exact ((h l j).1).trans hc'

/-- Realize the original grouped labels on the complete finite physical
section. The two contracted blocks satisfy the hypotheses of the
canonical datum constructor. -/
theorem physicalT3_chainSectionLabels_colored {n m : ℕ}
    (length : Fin 4 → ℕ) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (start : Fin 4 → Fin m) (path : (l : Fin 4) → PhysicalT3NeumannChain (Fin m) (length l)) :
    let color (i : Fin m) := decide ((ix i).1.1.val % 2 = 0)
    let black := color ∘ start
    let value := physicalT3ChainSlotValue length black start path
    let full (j : Fin (n+n+4)) :=
      let x := ix (value (physicalT3ChainGroupedSlots black edge j))
      (x.1,x.2.val)
    (∀ l j, color (path l j).1 = !black l ∧ color (path l j).2 = black l) →
      (∀ j, j.val < n → (full j).1.1.val % 2 = 0) ∧
      (∀ j, n ≤ j.val → j.val < n+n → (full j).1.1.val % 2 ≠ 0) := by
  intro color black value full h
  have hc := physicalT3_chainGroupedSlots_color color length edge start path h
  constructor
  · intro j hj
    let i : Fin n := ⟨j.val,hj⟩
    have hj' : j = Fin.castAdd 4 (Fin.castAdd n (edge (edge.symm i))) := by
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    have hc' := hc (edge.symm i) true
    rw [if_pos rfl, ← hj'] at hc'
    exact decide_eq_true_eq.mp hc'
  · intro j hj₁ hj₂
    let i : Fin n := ⟨j.val-n,by omega⟩
    have hj' : j = Fin.castAdd 4 (Fin.natAdd n (edge (edge.symm i))) := by
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [Fin.val_castAdd, Fin.val_natAdd, i]
      omega
    have hc' := hc (edge.symm i) false
    rw [if_neg Bool.false_ne_true, ← hj'] at hc'
    exact of_decide_eq_false hc'

/-- Conversely, colours of the native selected and receiving labels
become exactly the colours of the recovered starts and quadratic
slots. This identifies support before evaluating any matrix entry. -/
theorem physicalT3_chainSlotValue_color_of_groupedLabels {ι : Type*}
    (length : Fin 4 → ℕ) (black : Fin 4 → Bool) (color : ι → Bool)
    (val : PhysicalT3CorrectionPairSlots length → ι)
    (hcontract : ∀ s c, color (val (physicalT3ChainContractedSlot length black s c)) = c)
    (hrecv : ∀ l, color (val (physicalT3ChainReceivingSlot length black l)) = black l) :
    let assign := (physicalT3ChainSlotValueEquiv length black).symm val
    (∀ l, color (assign.1 l) = black l) ∧
      ∀ l j, color (assign.2 l j).1 = !black l ∧ color (assign.2 l j).2 = black l := by
  intro assign
  have hmove (l : Fin 4) (j : Fin (length l+1)) :
      color (val (physicalT3ChainMovingSlot length black l j)) = black l := by
    refine Fin.lastCases (hrecv l) (fun k => ?_) j
    have h := hcontract ⟨l,k⟩ (black l)
    rw [physicalT3ChainContractedSlot, if_pos rfl] at h
    exact h
  constructor
  · intro l
    exact hmove l 0
  · intro l j
    constructor
    · have h := hcontract ⟨l,j⟩ (!black l)
      have hn : (! (black l)) ≠ black l := by cases black l <;> decide
      rw [physicalT3ChainContractedSlot, if_neg hn] at h
      exact h
    · exact hmove l j.succ

end TiltedIsing.Impl.RG.Packet3
