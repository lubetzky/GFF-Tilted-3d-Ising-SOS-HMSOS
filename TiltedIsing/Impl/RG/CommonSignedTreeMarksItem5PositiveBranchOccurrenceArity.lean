-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveEnvelopeTarget

/-! # Arity restrictions of the actual positive branching occurrences -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Env

/-- Sum the envelopes of disjoint arity restrictions using the original
address type. The arity may be read after restoring the absolute query. -/
theorem of_arityRestrictions {P I : Type*} (row : P → I → ENNReal)
    (arity : P → I → ℕ) (C : ℕ → ENNReal)
    (hzero : ∀ u i, arity u i = 0 → row u i = 0)
    (h : ∀ r, Env (fun u i => if arity u i = r + 1 then row u i else 0) (C r)) :
    Env row (∑' r, C r) := by
  choose B hB hsum using h
  refine ⟨fun i => ∑' r, B r i, ?_, ?_⟩
  · intro u i
    by_cases hi : arity u i = 0
    · rw [hzero u i hi]
      exact zero_le
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact ((ite_eq_left (show arity u i = r + 1 from hr)).symm.le.trans (hB r u i)).trans
        (ENNReal.le_tsum (f := fun k => B k i) r)
  · rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum hsum

end Env

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Which factor is changed at the current Wick occurrence. -/
inductive WickMarkKind
  | child
  | treeLine
  | residualEntry

/-- Read the kind from a mark with dependent occurrence indices erased. -/
@[expose] def WickMarkKind.ofSum {I J K : Type} : I ⊕ (J ⊕ K) → WickMarkKind
  | .inl _ => .child
  | .inr (.inl _) => .treeLine
  | .inr (.inr _) => .residualEntry

private theorem WickMarkKind.split (m n : ℕ) (k : WickMarkKind) (a : ENNReal) :
    (if m = n then a else 0) =
      (if m = n ∧ k = .child then a else 0) +
      (if m = n ∧ k = .treeLine then a else 0) +
      (if m = n ∧ k = .residualEntry then a else 0) := by
  by_cases h : m = n <;> cases k <;> simp [h]

/-- Classify the original dependent mark without discarding its occurrence. -/
@[expose] noncomputable def sourceWickMarkKind (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool)
    (s : Item5RemainderSlot) (a : (X.sourceWickAddresses Y j unary s).Ix) : WickMarkKind :=
  WickMarkKind.ofSum a.2.1.2.2.2.2.2

/-- The arity of the complete Wick color at the restored slot, counted by
the number of its siblings. -/
@[expose] noncomputable def sourceWickSiblings (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (unary : Bool) (s : Item5RemainderSlot) (a : (X.sourceWickAddresses Y j unary s).Ix) :
    ℕ :=
  a.2.1.1.siblings

/-- The branching cutoff cannot select an arity-one Wick occurrence. -/
theorem sourceWickSiblings_ne_zero_of_branch_selected (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (F : Item5Cutoff)
    (a : (X.sourceWickAddresses Y j false s).Ix)
    (ha : a ∈ (X.sourceWickAddresses Y j false s).select F) :
    X.sourceWickSiblings Y j false s a ≠ 0 := by
  have hi := (Finset.mem_sigma.mp (Finset.mem_sigma.mp ha).2).1
  exact of_decide_eq_false (Finset.mem_filter.mp hi).2

/-- Restrict the common finite branch row to one arity and then sum its
translation-uniform envelopes over the actual arities. The restriction
acts on the original occurrence after restoration, leaving the complete
signed coefficient and its path and interaction weights together. -/
theorem sourceWickBranch_env_of_arityRestrictions (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (pull : Item5RelativeOccurrenceTransport (X.sourceWickAddresses Y j false))
    (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) (C : ℕ → ENNReal) :
    let A := X.sourceWickAddresses Y j false
    let row := item5RelativeOccurrenceRow A (pull m) F (Item5AddressFamily.allSegmentsWeight D τ keep)
      κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1))
    let arity (u : Pt) (a : Σ s : Item5RelativeSourceSlot m, (A (s.atAnchor 0)).Ix) :=
      X.sourceWickSiblings Y j false (a.1.atAnchor u) (pull m u a.1 a.2)
    (∀ r, Env (fun u i => if arity u i = r + 1 then row u i else 0) (C r)) →
    Env row (∑' r, C r) := by
  intro A row arity h
  refine Env.of_arityRestrictions row arity C (fun u a ha => ?_) h
  let i := pull m u a.1 a.2
  have hsel : i ∉ (A (a.1.atAnchor u)).select F := fun hs =>
    X.sourceWickSiblings_ne_zero_of_branch_selected Y j (a.1.atAnchor u) F i hs ha
  unfold row item5RelativeOccurrenceRow
  exact ite_eq_right hsel

/-- Assemble inherited children, line births and residual-entry births
on the same relative branching carrier. The three restrictions are
disjoint and reuse the original complete coefficient, including its
single path weight. Both the required activity and the variation stay
factored through the arity sum. -/
theorem sourceWickBranch_env_of_arityAndMarkKind (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (pull : Item5RelativeOccurrenceTransport (X.sourceWickAddresses Y j false))
    (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop)
    (q d : ENNReal) (Cchild Cline Centry : ℕ → ENNReal) :
    let A := X.sourceWickAddresses Y j false
    let row := item5RelativeOccurrenceRow A (pull m) F (Item5AddressFamily.allSegmentsWeight D τ keep)
      κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1))
    let W (r : ℕ) (k : WickMarkKind) (u : Pt)
        (a : Σ s : Item5RelativeSourceSlot m, (A (s.atAnchor 0)).Ix) :=
      let p := a.1.atAnchor u
      let i := pull m u a.1 a.2
      if X.sourceWickSiblings Y j false p i = r + 1 ∧ X.sourceWickMarkKind Y j false p i = k
      then row u a else 0
    (∀ r, Env (W r .child) (q * d * Cchild r)) →
    (∀ r, Env (W r .treeLine) (q * d * Cline r)) →
    (∀ r, Env (W r .residualEntry) (q * d * Centry r)) →
    Env row (q * d * (∑' r, (Cchild r + Cline r + Centry r))) := by
  intro A row W hchild hline hentry
  have hsplit := X.sourceWickBranch_env_of_arityRestrictions Y j m pull F κ b τ keep
    (fun r => q * d * (Cchild r + Cline r + Centry r))
  have hEnv := hsplit fun r => by
    refine (((hchild r).add (hline r)).add (hentry r)).of_le (fun u v => ?_) ?_
    · let p := v.1.atAnchor u
      let i := pull m u v.1 v.2
      exact (WickMarkKind.split (X.sourceWickSiblings Y j false p i) (r + 1)
        (X.sourceWickMarkKind Y j false p i) (row u v)).le
    · rw [mul_add, mul_add]
  rw [ENNReal.tsum_mul_left] at hEnv
  exact hEnv

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
