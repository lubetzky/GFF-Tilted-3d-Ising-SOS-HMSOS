-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainPaths
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # The sign of the receiving rotation on labelled chain slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private def sigmaFinSplit {n : ℕ} (A : Fin (n+1) → Type*) :
    (Σ i, A i) ≃ A 0 ⊕ (Σ i : Fin n, A i.succ) where
  toFun := fun ⟨i,x⟩ => Fin.cases (motive := fun j => A j → _)
    Sum.inl (fun j y => Sum.inr ⟨j,y⟩) i x
  invFun := Sum.elim (fun x => ⟨0,x⟩) (fun ⟨i,x⟩ => ⟨i.succ,x⟩)
  left_inv := by
    rintro ⟨i,x⟩
    induction i using Fin.cases <;> rfl
  right_inv := by
    rintro (x | ⟨i,x⟩) <;> rfl

private theorem sign_sigmaFin {n : ℕ} {A : Fin n → Type*}
    [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)] (e : ∀ i, Equiv.Perm (A i)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight e) = ∏ i, (e i).sign := by
  induction n with
  | zero =>
    have h : Equiv.sigmaCongrRight e = 1 :=
      Equiv.ext fun x => x.1.elim0
    simp [h]
  | succ n ih =>
    let f := (e 0).sumCongr (Equiv.sigmaCongrRight fun i : Fin n => e i.succ)
    calc
      _ = f.sign := Equiv.Perm.sign_eq_sign_of_equiv (Equiv.sigmaCongrRight e) f (sigmaFinSplit A)
        (by
          rintro ⟨i,x⟩
          induction i using Fin.cases <;> rfl)
      _ = _ := by
        dsimp only [f]
        rw [Equiv.Perm.sign_sumCongr, ih, Fin.prod_univ_succ]

/-- On leg `l`, the moving slots consist of the primitive slot followed
by one outgoing slot per insertion. The other slot of each compensator
is stationary in this permutation. -/
abbrev PhysicalT3CorrectionChainSlots (length : Fin 4 → ℕ) :=
  Σ l : Fin 4, Fin (length l + 1) ⊕ Fin (length l)

/-- Rotate each moving column so that successive chain positions are
adjacent in contraction order and the final receiving label returns to
the position of its primitive slot. -/
@[expose] def physicalT3CorrectionChainRotation (length : Fin 4 → ℕ) :
    Equiv.Perm (PhysicalT3CorrectionChainSlots length) :=
  Equiv.sigmaCongrRight (fun l => (Fin.cycleRange (Fin.last (length l))).sumCongr 1)

/-- The rotation sends a moving slot to the next slot of the same leg. -/
theorem physicalT3_chainRotation_apply_link (length : Fin 4 → ℕ) (l : Fin 4)
    (j : Fin (length l)) :
    physicalT3CorrectionChainRotation length ⟨l,Sum.inl j.castSucc⟩ = ⟨l,Sum.inl j.succ⟩ := by
  have h : Fin.cycleRange (Fin.last (length l)) j.castSucc = j.succ :=
    Fin.ext (Fin.coe_cycleRange_of_lt (Fin.castSucc_lt_last j))
  change (⟨l, Sum.inl (Fin.cycleRange (Fin.last (length l)) j.castSucc)⟩ :
    PhysicalT3CorrectionChainSlots length) = _
  rw [h]

/-- The final outgoing slot rotates to the first position on its leg. -/
theorem physicalT3_chainRotation_apply_last (length : Fin 4 → ℕ) (l : Fin 4) :
    physicalT3CorrectionChainRotation length ⟨l,Sum.inl (Fin.last (length l))⟩ =
      ⟨l,Sum.inl 0⟩ := by
  change (⟨l, Sum.inl (Fin.cycleRange (Fin.last (length l)) (Fin.last (length l)))⟩ :
    PhysicalT3CorrectionChainSlots length) = _
  rw [Fin.cycleRange_self]

/-- One link changes the sign once, independently of the leg colour
and of the values attached to the labels. -/
theorem physicalT3_chainRotation_sign (length : Fin 4 → ℕ) :
    (physicalT3CorrectionChainRotation length).sign =
      (-1 : ℤˣ) ^ ∑ l, length l := by
  let e (l : Fin 4) : Equiv.Perm (Fin (length l + 1) ⊕ Fin (length l)) :=
    (Fin.cycleRange (Fin.last (length l))).sumCongr 1
  calc
    _ = ∏ l, (e l).sign := sign_sigmaFin e
    _ = _ := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro l _
      dsimp only [e]
      rw [Equiv.Perm.sign_sumCongr, map_one, mul_one, Fin.sign_cycleRange] <;> rfl

/-- Slots in primitive-then-quadratic order. Each quadratic slot
carries its original colour, with `true` denoting black. -/
abbrev PhysicalT3CorrectionPairSlots (length : Fin 4 → ℕ) :=
  Fin 4 ⊕ ((Σ l : Fin 4, Fin (length l)) × Bool)

/-- Identify the primitive and the matching-colour quadratic slots
as the moving column on each leg. The other colour belongs to the
stationary column. -/
@[expose] def physicalT3_correctionPairSlotsEquiv
    (length : Fin 4 → ℕ) (black : Fin 4 → Bool) :
    PhysicalT3CorrectionPairSlots length ≃ PhysicalT3CorrectionChainSlots length where
  toFun
    | .inl l => ⟨l, .inl 0⟩
    | .inr (⟨l,j⟩,colour) =>
      if colour = black l then ⟨l, .inl j.succ⟩ else ⟨l, .inr j⟩
  invFun
    | ⟨l,.inl k⟩ => Fin.cases (Sum.inl l) (fun j => Sum.inr (⟨l,j⟩,black l)) k
    | ⟨l,.inr j⟩ => .inr (⟨l,j⟩,!black l)
  left_inv := by
    rintro (l | ⟨⟨l,j⟩,colour⟩)
    · rfl
    · cases colour <;> cases hc : black l <;> simp [hc]
  right_inv := by
    rintro ⟨l, k | j⟩
    · induction k using Fin.cases <;> simp
    · cases hc : black l <;> simp [hc]

/-- In primitive-then-pair slots, place each final receiving label at
its primitive position and each old moving label at the next pair
position. The pair's opposite-colour label stays fixed. -/
@[expose] def physicalT3CorrectionPairRotation
    (length : Fin 4 → ℕ) (black : Fin 4 → Bool) :
    Equiv.Perm (PhysicalT3CorrectionPairSlots length) :=
  (physicalT3_correctionPairSlotsEquiv length black).symm.permCongr
    (physicalT3CorrectionChainRotation length).symm

/-- The receiving permutation in primitive-then-pair slots has one
minus sign per insertion, for every colour assignment. -/
theorem physicalT3_correctionPairRotation_sign (length : Fin 4 → ℕ) (black : Fin 4 → Bool) :
    (physicalT3CorrectionPairRotation length black).sign =
      (-1 : ℤˣ) ^ ∑ l, length l := by
  rw [physicalT3CorrectionPairRotation, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_symm, physicalT3_chainRotation_sign]

/-- For the profile recovered from a native tagged tree, the
reference receiving rotation has exactly one sign per correction
insertion. -/
theorem physicalT3_taggedQuartic_chainRotation_sign
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let length (l : Fin 4) := G.dist (a.owner (Fin.natAdd (q+q) (π.symm l))) tag
    (physicalT3CorrectionChainRotation length).sign = (-1 : ℤˣ)^n := by
  intro G length
  rw [physicalT3_chainRotation_sign, physicalT3_taggedQuartic_chainLength_sum a tag hlen hS h π]

/-- For a fixed reference chain assignment, the orbit labels place all
children and choose the orders of the primitive word and the two slots
of each compensator. -/
abbrev PhysicalT3LabelledCorrectionOrbit (length : Fin 4 → ℕ) (n : ℕ) :=
  (Option (Σ l : Fin 4, Fin (length l)) ≃ Fin (n+1)) × Equiv.Perm (Fin 4) ×
    ((Σ l : Fin 4, Fin (length l)) → Equiv.Perm (Fin 2))

/-- The order of the proposed labelled orbit supplies the connected
factorial and exactly one factorial for each original child word. -/
theorem physicalT3_labelledCorrectionOrbit_card (length : Fin 4 → ℕ) (n : ℕ)
    (h : (∑ l, length l) = n) :
    Fintype.card (PhysicalT3LabelledCorrectionOrbit length n) =
      (n+1).factorial * Nat.factorial 4 * (Nat.factorial 2)^n := by
  let Step := Σ l : Fin 4, Fin (length l)
  have hk : Fintype.card Step = n := by simp [Step, Fintype.card_sigma, h]
  let e : Option Step ≃ Fin (n+1) := Fintype.equivOfCardEq (by simp [hk])
  have he : Fintype.card (Option Step ≃ Fin (n+1)) = (n+1).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _)), Fintype.card_perm, Fintype.card_fin]
  change Fintype.card ((Option Step ≃ Fin (n+1)) × Equiv.Perm (Fin 4) ×
    (Step → Equiv.Perm (Fin 2))) = _
  simp only [Fintype.card_prod, he, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, hk,
    Nat.mul_assoc]

/-- A pair index with separate black and white blocks is a pair index
together with a slot in the pair. -/
@[expose] def physicalT3_repeatedPairSlotEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun (i,c) => if c = 0 then .inl i else .inr i
  left_inv := by rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i,c⟩
    fin_cases c <;> rfl

/-- Convert the native black block followed by the white block to
successive black–white pairs in the same edge order. -/
@[expose] def physicalT3CorrectionPairShuffle (n : ℕ) : Equiv.Perm (Fin (n+n)) :=
  finSumFinEquiv.symm.trans ((physicalT3_repeatedPairSlotEquiv n).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_two n))))

private theorem pairShuffle_black (n : ℕ) (j : Fin n) :
    (physicalT3CorrectionPairShuffle n (Fin.castAdd n j)).val = 2*j.val := by
  unfold physicalT3CorrectionPairShuffle
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  exact Nat.zero_add _

private theorem pairShuffle_white (n : ℕ) (j : Fin n) :
    (physicalT3CorrectionPairShuffle n (Fin.natAdd n j)).val = 1 + 2*j.val := by
  unfold physicalT3CorrectionPairShuffle
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- One interchange occurs for each white slot that precedes a later
black slot in pair order. This is the Wick pair normalization. -/
theorem physicalT3_correctionPairShuffle_sign (n : ℕ) :
    (physicalT3CorrectionPairShuffle n).sign = (-1 : ℤˣ) ^ (n * (n-1) / 2) := by
  let σ := physicalT3CorrectionPairShuffle n
  let f (i j : Fin (n+n)) : ℤˣ := if i < j then (if σ i < σ j then 1 else -1) else 1
  have hsign : σ.sign = ∏ i, ∏ j, f i j := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    apply Finset.prod_congr rfl
    intro i _
    have hfilter : Finset.univ.filter (fun j : Fin (n+n) => i < j) = Finset.Ioi i := by
      ext j
      simp
    rw [← hfilter, Finset.prod_filter]
  have bb (i j : Fin n) : f (Fin.castAdd n i) (Fin.castAdd n j) = 1 := by
    simp only [f, σ, Fin.lt_def, Fin.val_castAdd, pairShuffle_black]
    split_ifs <;> first | rfl | omega
  have bw (i j : Fin n) :
      f (Fin.castAdd n i) (Fin.natAdd n j) = if j < i then -1 else 1 := by
    have hi := i.isLt
    simp only [f, σ, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, pairShuffle_black, pairShuffle_white]
    split_ifs <;> first | rfl | omega
  have wb (i j : Fin n) : f (Fin.natAdd n i) (Fin.castAdd n j) = 1 := by
    have hj := j.isLt
    simp only [f, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  have ww (i j : Fin n) : f (Fin.natAdd n i) (Fin.natAdd n j) = 1 := by
    simp only [f, σ, Fin.lt_def, Fin.val_natAdd, pairShuffle_white]
    split_ifs <;> first | rfl | omega
  have hrow (i : Fin n) : (∏ j : Fin n, if j < i then (-1 : ℤˣ) else 1) = (-1) ^ i.val := by
    have hs : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by
      ext j
      simp
    calc
      _ = ∏ j ∈ Finset.Iio i, (-1 : ℤˣ) := by rw [← hs, Finset.prod_filter]
      _ = _ := by rw [Finset.prod_const, Fin.card_Iio]
  have hblack (i : Fin n) : (∏ j, f (Fin.castAdd n i) j) = (-1) ^ i.val := by
    rw [Fin.prod_univ_add]
    simp only [bb, bw, Finset.prod_const_one, one_mul, hrow]
  have hwhite (i : Fin n) : (∏ j, f (Fin.natAdd n i) j) = 1 := by
    rw [Fin.prod_univ_add]
    simp only [wb, ww, Finset.prod_const_one, mul_one]
  change σ.sign = _
  rw [hsign, Fin.prod_univ_add]
  simp only [hblack, hwhite, Finset.prod_const_one, mul_one]
  have hs : (∑ i : Fin n, i.val) = ∑ i ∈ Finset.range n, i :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
  rw [Finset.prod_pow_eq_pow_sum, hs, Finset.sum_range_id]

/-- The shuffle contributes exactly the factor used by the native Wick
channel. Their product is one. -/
theorem physicalT3_correctionPairShuffle_mul_pairNormalization (n : ℕ) :
    ((physicalT3CorrectionPairShuffle n).sign : ℂ) * Grassmann.pairNormalization n = 1 := by
  have h : ((physicalT3CorrectionPairShuffle n).sign : ℂ) = Grassmann.pairNormalization n := by
    rw [physicalT3_correctionPairShuffle_sign]
    simp [Grassmann.pairNormalization]
  rw [h, Grassmann.pairNormalization_mul_self]

end TiltedIsing.Impl.RG.Packet3
