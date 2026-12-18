-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainLayout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNeumannSupport
import Mathlib.Tactic

/-! # Neumann factors on the original grouped chain labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Assign physical coordinates to the original primitive and quadratic
slots of the four reference chains. The labels are kept independently
of this value map. -/
@[expose] def physicalT3ChainSlotValue {ι : Type*} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) (start : Fin 4 → ι)
    (path : (l : Fin 4) → PhysicalT3NeumannChain ι (length l)) :
    PhysicalT3CorrectionPairSlots length → ι
  | .inl l => start l
  | .inr (⟨l,j⟩,c) => if c = black l then (path l j).2 else (path l j).1

/-- Read back the paths from the physical values assigned to original
labelled slots. This is a bijection even when values of distinct slots
agree. The incidence data specify which slot is contracted at each
step and which has the outgoing colour. -/
@[expose] def physicalT3ChainSlotValueEquiv {ι : Type*} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) :
    ((Fin 4 → ι) × ((l : Fin 4) → PhysicalT3NeumannChain ι (length l))) ≃
      (PhysicalT3CorrectionPairSlots length → ι) where
  toFun a := physicalT3ChainSlotValue length black a.1 a.2
  invFun val := (val ∘ Sum.inl,
    fun l j => (val (.inr (⟨l,j⟩,!black l)), val (.inr (⟨l,j⟩,black l))))
  left_inv := by
    rintro ⟨start,path⟩
    refine Prod.ext rfl ?_
    funext l j
    cases h : black l <;> simp [physicalT3ChainSlotValue, h]
  right_inv := by
    intro val
    funext slot
    obtain l | ⟨⟨l,j⟩,c⟩ := slot
    · rfl
    · cases h : black l <;> cases c <;> simp [physicalT3ChainSlotValue, h]

/-- An original moving slot has the initial or outgoing coordinate
given by the chain, depending on its position. -/
theorem physicalT3_chainSlotValue_moving {ι : Type*} (length : Fin 4 → ℕ)
    (black : Fin 4 → Bool) (start : Fin 4 → ι)
    (path : (l : Fin 4) → PhysicalT3NeumannChain ι (length l))
    (l : Fin 4) (j : Fin (length l + 1)) :
    physicalT3ChainSlotValue length black start path (physicalT3ChainMovingSlot length black l j) =
      Fin.cons (α := fun _ => ι) (start l) (Prod.snd ∘ path l) j := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j => simp [physicalT3ChainMovingSlot, physicalT3ChainSlotValue]

/-- Pair the predecessor coordinate with the opposite-colour slot of
the next child. The covariance sees the original black–white order
even on a white chain. The compensating matrix always uses the
original black–white child word. -/
theorem physicalT3_neumannLink_eq_chainSlotProduct {ι : Type*}
    (C J : Matrix ι ι ℂ) (length : Fin 4 → ℕ) (black : Fin 4 → Bool) (start : Fin 4 → ι)
    (path : (l : Fin 4) → PhysicalT3NeumannChain ι (length l))
    (s : Σ l : Fin 4, Fin (length l)) :
    let value := physicalT3ChainSlotValue length black start path
    let move : Fin (length s.1+1) → ι := Fin.cons (start s.1) (Prod.snd ∘ path s.1)
    physicalT3NeumannLink C J (black s.1) (move s.2.castSucc) (path s.1 s.2).1 (move s.2.succ) =
      -(C (value (physicalT3ChainContractedSlot length black s true))
          (value (physicalT3ChainContractedSlot length black s false)) *
        J (value (.inr (s,true))) (value (.inr (s,false)))) := by
  obtain ⟨l,j⟩ := s
  intro value move
  have hv : value (physicalT3ChainMovingSlot length black l j.castSucc) = move j.castSucc :=
    physicalT3_chainSlotValue_moving length black start path l j.castSucc
  simp only [physicalT3ChainContractedSlot, Sigma.fst, Sigma.snd]
  cases h : black l <;> simp only [h, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
    rw [hv] <;> simp [value, move, physicalT3NeumannLink, physicalT3ChainSlotValue, h]

/-- The complete product of signed Neumann summands, with one
receiving test for each leg. All covariance and compensator factors
are read on the original labelled slots, and the sign contributes
one minus per insertion. -/
theorem physicalT3_neumannChainsWeight_eq_chainSlotProduct {ι : Type*}
    (C J : Matrix ι ι ℂ) (length : Fin 4 → ℕ) (black : Fin 4 → Bool) (start : Fin 4 → ι)
    (path : (l : Fin 4) → PhysicalT3NeumannChain ι (length l))
    (test : Fin 4 → ι → ℂ) :
    let value := physicalT3ChainSlotValue length black start path
    (∏ l, physicalT3NeumannChainWeight C J (black l) (test l) (length l) (start l) (path l)) =
      (-1 : ℂ)^(∑ l, length l) *
      (∏ s : Σ l : Fin 4, Fin (length l),
        C (value (physicalT3ChainContractedSlot length black s true))
          (value (physicalT3ChainContractedSlot length black s false))) *
      (∏ s : Σ l : Fin 4, Fin (length l), J (value (.inr (s,true))) (value (.inr (s,false)))) *
      (∏ l, test l (value (physicalT3ChainReceivingSlot length black l))) := by
  intro value
  let cov (s : Σ l : Fin 4, Fin (length l)) :=
    C (value (physicalT3ChainContractedSlot length black s true))
      (value (physicalT3ChainContractedSlot length black s false))
  let comp (s : Σ l : Fin 4, Fin (length l)) :=
    J (value (.inr (s,true))) (value (.inr (s,false)))
  have hrow (l : Fin 4) :
      physicalT3NeumannChainWeight C J (black l) (test l) (length l) (start l) (path l) =
        (∏ j : Fin (length l), -(cov ⟨l,j⟩ * comp ⟨l,j⟩)) *
          test l (value (physicalT3ChainReceivingSlot length black l)) := by
    rw [physicalT3_neumannChainWeight_eq_prod]
    have hrecv : value (physicalT3ChainReceivingSlot length black l) =
        Fin.cons (α := fun _ => ι) (start l) (Prod.snd ∘ path l) (Fin.last (length l)) :=
      physicalT3_chainSlotValue_moving length black start path l _
    rw [hrecv]
    congr 1
    exact Finset.prod_congr rfl fun j _ =>
      physicalT3_neumannLink_eq_chainSlotProduct C J length black start path ⟨l,j⟩
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_sigma' (fun l j => -(cov ⟨l,j⟩ * comp ⟨l,j⟩))]
  dsimp only [cov, comp]
  have h (s : Σ l : Fin 4, Fin (length l)) :
      -(C (value (physicalT3ChainContractedSlot length black s true))
        (value (physicalT3ChainContractedSlot length black s false)) *
        J (value (.inr (s,true))) (value (.inr (s,false)))) =
      (-1 : ℂ) * C (value (physicalT3ChainContractedSlot length black s true))
        (value (physicalT3ChainContractedSlot length black s false)) *
        J (value (.inr (s,true))) (value (.inr (s,false))) := by ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_sigma, Fintype.card_fin]

/-- Labelling the four chains by the receiving slots absorbs the
alternating upper determinant. The factorial from relabelling the
ordered primitive words cancels their `1/4!` normalization. The
weight may include the symmetric total-order condition on the chains. -/
theorem physicalT3_sum_quarticDet_eq_receivingProduct {A : Type*} [Fintype A]
    (w : (Fin 4 → A) → ℂ) (test : A → Fin 4 → ℂ)
    (h : ∀ (a : Fin 4 → A) (σ : Equiv.Perm (Fin 4)),
      w (a ∘ σ) = (σ.sign : ℂ) * w a) :
    (∑ a : Fin 4 → A, (w a / (Nat.factorial 4 : ℂ)) *
      (Matrix.of (fun i j => test (a i) j)).det) =
      ∑ a : Fin 4 → A, w a * ∏ i, test (a i) i := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (σ : Equiv.Perm (Fin 4)) :
      (∑ a : Fin 4 → A, w a / (Nat.factorial 4 : ℂ) *
          ((σ.sign : ℂ) * ∏ i, test (a (σ i)) i)) =
        ∑ a : Fin 4 → A, (w a * ∏ i, test (a i) i) / (Nat.factorial 4 : ℂ) := by
    let E := Equiv.piCongrLeft' (fun _ : Fin 4 => A) σ.symm
    apply Fintype.sum_equiv E
    intro a
    change _ = (w (a ∘ σ) * ∏ i, test (a (σ i)) i) / (Nat.factorial 4 : ℂ)
    rw [h]
    ring
  simp_rw [hh, ← Finset.sum_div]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (Nat.factorial 4 : ℂ) ≠ 0 := by norm_num
  field_simp

end TiltedIsing.Impl.RG.Packet3
