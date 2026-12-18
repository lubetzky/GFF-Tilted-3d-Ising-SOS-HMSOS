-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedBranch
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSources

import all TiltedIsing.Impl.RG.RouteBSuccessorCarry
import Mathlib.Tactic

/-! # Incoming source and ordinary masses on the untouched prefix -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The untouched sourced child uses the incoming cap at its allocated
ordered subword. Only the singleton needs the prepared local leaf. -/
theorem packet9_untouchedAllocatedSource_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (Y P : Item5PrescribedExpansion D) (j p : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (owner : Fin (m + 1) → Fin r) (i : Fin r)
    (hi : i ∈ Set.range owner) {κ b τ C N : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (Cap : ℕ → ENNReal)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N)
    (hIn : ∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)),
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (j + 1) (some p) ≤ Cap q) :
    let X := match p with
      | 0 => P.toPrimitive
      | n + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min n (j + 2))
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let q := (item5AllocationSlots owner i).length - 1
    (∀ e v w, ‖X.source J e v w‖ ≤ C) → ‖1 + KernelChart.z H‖ ≤ 2 →
    packet9TestedPositiveCoverMass
      (packet9SourcedCutoffInput (D := D) H (X.source J) F τ (fun _ => True) (X.addressRemainder J))
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤
      Cap q + if q = 0 then ENNReal.ofReal (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) *
        b ^ 2 * s * C * N)) else 0 := by
  intro X J H s q hΓ hζ
  let n := (item5AllocationSlots owner i).length
  have hn : n ≠ 0 := by
    obtain ⟨a, ha⟩ := hi
    exact Nat.ne_of_gt (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩))
  obtain ⟨d, hd : n = d + 1⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hq : q = d := by change n - 1 = d; omega
  let sub : Fin (d + 1) ↪o Fin (m + 1) :=
    (Fin.castOrderIso hd.symm).toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono _ (packet9_item5AllocationSlots_strictMono owner i))
  let f : Fin n → CoefficientRgEdge → ℂ := fun a => A (item5AllocationSlotsEquiv owner i a).val
  have htest (U : SourceWord → Raw) :
      packet9TestedPositiveCoverMass U f κ b s = packet9TestedPositiveCoverMass U (A ∘ sub) κ b s := by
    have castMass {q n : ℕ} (h : q = n) (f : Fin n → CoefficientRgEdge → ℂ) :
        packet9TestedPositiveCoverMass U f κ b s =
          packet9TestedPositiveCoverMass U (fun a : Fin q => f (Fin.cast h a)) κ b s := by
      subst q
      rfl
    exact castMass hd.symm f
  have hread :
      packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder J))
        (A ∘ sub) κ b s = packet9RouteBTailIncomingMass Y P (A ∘ sub) F κ b τ J (some p) := by
    cases p with
    | zero => rfl
    | succ k =>
      let L := P.toPrimitive.replaceBefore Y.toPrimitive (min k (J + 1))
      let R := P.toPrimitive.replaceBefore Y.toPrimitive (min k J)
      have he : L.addressRemainder J = R.addressRemainder J := by
        by_cases hk : k ≤ J
        · simp only [L, R, min_eq_left hk, min_eq_left (hk.trans (Nat.le_succ J))]
        · exact incomingRemainder_eq_of_visited P.toPrimitive Y.toPrimitive J _ _ (by omega) (by omega)
      change packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
        (L.addressRemainder J)) (A ∘ sub) κ b s =
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
          (R.addressRemainder J)) (A ∘ sub) κ b s
      rw [he]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  change packet9TestedPositiveCoverMass _ f κ b s ≤ _
  rw [htest, hq]
  cases d with
  | zero =>
    refine (packet9SourcedCutoffInput_testedSingleton_le (Nat.succ_ne_zero j) H (X.source J) F τ
      (X.addressRemainder J) (A ∘ sub) hκ hb hs hC hΓ (hA (sub 0)).1 (hA (sub 0)).2).trans ?_
    rw [hread, ite_eq_left rfl, add_comm (Cap 0), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hζ' : ‖1 + KernelChart.z H‖ₑ ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hζ
    exact add_le_add (mul_le_mul_left hζ' _) (hIn 0 sub)
  | succ d =>
    rw [ite_eq_right (Nat.succ_ne_zero d), add_zero]
    refine (packet9SourcedCutoffInput_testedMany_le H (X.source J) F τ (X.addressRemainder J)
      (A ∘ sub) hb hs.le).trans ?_
    rw [hread]
    exact hIn (d + 1) sub

/-- An ordinary untouched sibling uses the common ordinary cutoff
bound for its own prefix and the local ordinary activity at that shell. -/
theorem packet9_untouchedOrdinaryChild_le_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k i : Fin r) (hi : i ≠ k)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Y : Item5PrescribedExpansion D) (j p : ℕ) (F : Item5Cutoff)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hb : 1 ≤ b) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1)) :
    let J := j + 1
    let X := match p with
      | 0 => P.toPrimitive
      | n + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min n (J + 1))
    inheritedEmptyChildBudget X X j F κ τ b (M * infraredScale D.shell J)
      (fun _ => True) k i ≤ ENNReal.ofReal ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) := by
  intro J X
  let birth : Option ℕ := match p with
    | 0 => none
    | n + 1 => some (min n J)
  have hb' : birth.getD 0 ≤ J := by
    cases p with
    | zero => exact Nat.zero_le _
    | succ n => exact min_le_right n J
  have hX : X = birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Y.toPrimitive) ∨
      X = P.toPrimitive.replaceBefore Y.toPrimitive (birth.elim 0 Nat.succ) := by
    cases p with
    | zero => exact Or.inl rfl
    | succ n =>
      by_cases hn : n ≤ J
      · left
        simp only [X, birth, Option.elim_some, min_eq_left hn, min_eq_left (hn.trans (Nat.le_succ J))]
      · right
        simp only [X, birth, Option.elim_some, min_eq_right (Nat.lt_of_not_ge hn).le,
          min_eq_right (by omega : J + 1 ≤ n)]
  have hhist : X.history J = P.history J ∨ X.history J = Y.history J := by
    cases p with
    | zero => exact Or.inl rfl
    | succ n =>
      change (if J < min n (J + 1) then Y.history J else P.history J) = P.history J ∨ _
      split
      · exact Or.inr (ite_eq_left ‹_›)
      · exact Or.inl rfl
  have noTags (V : Item5PrescribedExpansion D) :
      V.OrdinaryEndpointBudget κWide (2 * b) J ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have hc := hCommon P Y J F ∅ hδ hδε zero_le_one le_rfl hP hY hD
    (noTags P) (noTags Y) birth J hb' le_rfl false
  have hmax : max ‖(X.history J).1‖ ‖(X.history J).2‖ ≤ δ := by
    have ht (V : Item5PrescribedExpansion D)
        (hV : V.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 J) :
        max ‖(V.history J).1‖ ‖(V.history J).2‖ ≤ δ := by
      have hv := hV.2.2.2.2.2.2 J le_rfl
      exact max_le hv.1 (hv.2.1.trans hc.2.2.2.2.2.1)
    rcases hhist with he | he
    · rw [he]; exact ht P hP
    · rw [he]; exact ht Y hY
  have hζ : ‖1 + (X.history J).2‖ ≤ 2 := by
    have hz := (le_max_right _ _).trans (hmax.trans hc.2.2.2.1)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [hz]
  have hreg :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X J F τ (fun _ => True) k i)
        κ b (infraredScale D.shell J) (infraredScale D.shell J) ≤ ENNReal.ofReal (B₀ * δ) := by
    have hcap := (hc.2.2.1 X hX).1
    unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
    simp only [hi, ite_false, ite_self, Bool.false_eq_true, false_implies] at ⊢ hcap
    exact hcap
  refine (inheritedEmptyChildBudget_le_of_history X X j F κ τ b M hb hM rfl
    (fun _ => True) k i δ hζ (hmax.trans hc.2.2.2.1) (fun _ => hmax) _ hreg).trans_eq ?_
  rw [ite_eq_left (show i ≠ k ∧ True from ⟨hi, trivial⟩)]
  have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
  rw [← ENNReal.ofReal_add (mul_nonneg hB₀ hδ) (mul_nonneg hC hδ), add_mul]

end TiltedIsing.Impl.RG.Weak51
end
