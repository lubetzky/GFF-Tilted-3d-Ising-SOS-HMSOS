-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveTrim

import Mathlib.Tactic

/-! # Recursive substitutions in the simultaneous field prefix -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RemainderSlot

/-- Restore the relative ordinary field before exterior averaging. A
positive allocated word keeps its source-relative position convention. -/
noncomputable def exteriorProbe (D : KernelChart) :
    (s : Item5RemainderSlot) → Equiv.Perm (Fin s.degree) → Item5WeightedProbe
  | ⟨[], 0, a, x⟩, _ => ⟨⟨[], 0, a, x⟩, 0⟩
  | ⟨[], n + 1, a, x⟩, π =>
    let l := a ∘ π
    let y := x ∘ π
    ⟨⟨[], n + 1, l, fun i => y i - y 0⟩,
      if 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (l i).1) then
        ((n + 1).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) *
          renormalizedLatticeCharacter (jetWordMomentum D.p l) (y 0)
      else 0⟩
  | ⟨e :: es, n, a, x⟩, π =>
    ⟨⟨e :: es, n, a ∘ π, x ∘ π⟩, (n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)⟩

/-- The exterior probes give the actual ordinary reconstruction or the
normalized sourced exterior average, according to the allocated word. -/
theorem sum_exteriorProbe (D : KernelChart) (s : Item5RemainderSlot) (K : SourceWord → Raw) :
    (∑ π, (s.exteriorProbe D π).eval K) =
      (match s.word with
      | [] => (JetKernel.ofRelative D.p (fun n a x => K [] (n + 1) a x.val)).value
      | e :: es => fun n a x => jetKernelOneStepAlternating (K (e :: es) n) a x)
        s.degree s.legs s.positions := by
  rcases s with ⟨e, n, a, x⟩
  cases e with
  | nil =>
    cases n with
    | zero =>
      simp only [exteriorProbe, Item5WeightedProbe.eval, zero_mul, Finset.sum_const_zero]
      exact ((JetKernel.ofRelative D.p (fun n a x => K [] (n + 1) a x.val)).support
        0 a (by omega) x).symm
    | succ n =>
      change _ = jetAntisymmetrize
        (jetRestoreRelative D.p (fun n a x => K [] (n + 1) a x.val)) (n + 1) a x
      rw [jetAntisymmetrize, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      simp only [exteriorProbe, Item5WeightedProbe.eval, jetRestoreRelative]
      split_ifs <;> ring
  | cons e es =>
    simp only [exteriorProbe, Item5WeightedProbe.eval, jetKernelOneStepAlternating, Finset.mul_sum,
      mul_assoc]

end Item5RemainderSlot

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- All unchanged nonidentity terms at a field coefficient, grouped by
the original exterior permutation, color, Wick and allocation labels. -/
noncomputable def expandFieldRows (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5FiniteExpansion :=
  let H : Hist j := fun i => B.history i.val
  .bind Finset.univ fun π =>
    let p := s.exteriorProbe D π
    .scale p.weight (.bind (Item5UnmarkedFieldAddress.window (e := p.slot.word)
      D j (F.lattice j) p.slot.positions) fun i =>
        i.2.expandChildren (D := D) H (B.source j) i.1.datum.mask (B.paired j).value
          (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
          (fun l => p.slot.positions (Fin.cast i.1.external_eq l)) earlier)

/-- All marked nonidentity terms at the simultaneous field coefficient. -/
noncomputable def expandFieldMarks (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5FiniteExpansion :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind Finset.univ fun π =>
    let p := s.exteriorProbe D π
    .scale p.weight (.bind (Item5FieldRootAddress.window (e := p.slot.word)
      D j (F.lattice j) p.slot.positions) fun i =>
        i.2.expandChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
          (X.paired j).value (Y.paired j).value
          (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
          (fun l => p.slot.positions (Fin.cast i.1.external_eq l)) old new marked)

private theorem value_expandFieldRows (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5FiniteExpansion)
    (he : ∀ t, (earlier t).value = t.read (B.centeredPrefix F j)) :
    (B.expandFieldRows F j s earlier).value =
      ∑ π, (s.exteriorProbe D π).eval ((B.centeredPrefix F j).unalternated
        (fun i : Fin (j + 1) => B.history i.val) (B.source j) (F.lattice j) (B.paired j)) := by
  simp only [expandFieldRows, Item5FiniteExpansion.value_bind, Item5FiniteExpansion.value_scale,
    Item5WeightedProbe.eval]
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  rw [← Item5UnmarkedFieldAddress.sum_window]
  apply Finset.sum_congr rfl
  intro i _
  exact i.2.value_expandChildren (B.centeredPrefix F j) _ _ _ _ _ _ earlier he

private theorem value_expandFieldMarks (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5FiniteExpansion)
    (ho : ∀ t, (old t).value = t.read (X.centeredPrefix F j))
    (hn : ∀ t, (new t).value = t.read (Y.centeredPrefix F j))
    (hm : ∀ t, (marked t).value = t.read (Y.centeredPrefix F j) - t.read (X.centeredPrefix F j)) :
    (X.expandFieldMarks Y F j s old new marked).value =
      ∑ π, (s.exteriorProbe D π).eval (fun e =>
        (X.centeredPrefix F j).unalternatedChange (Y.centeredPrefix F j)
          (fun i : Fin (j + 1) => X.history i.val) (fun i => Y.history i.val) (X.source j) (Y.source j)
          (F.lattice j) (X.paired j) (Y.paired j) e) := by
  simp only [expandFieldMarks, Item5FiniteExpansion.value_bind, Item5FiniteExpansion.value_scale,
    Item5WeightedProbe.eval]
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  rw [← Item5FieldRootAddress.sum_window]
  apply Finset.sum_congr rfl
  intro i _
  exact i.2.value_expandChildren (X.centeredPrefix F j) (Y.centeredPrefix F j)
    _ _ _ _ _ _ _ _ _ old new marked ho hn hm

/-- The identity input and all unchanged Wick rows have disjoint addresses. -/
noncomputable def expandField (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5FiniteExpansion :=
  .bind (Finset.univ : Finset Bool) fun
    | false => Item5CarryPart.expand (D := D) (fun i : Fin (j + 1) => B.history i.val)
        (B.source j) s earlier
    | true => B.expandFieldRows F j s earlier

/-- The marked carry and marked Wick rows are summed on the same shell. -/
noncomputable def expandFieldChange (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5FiniteExpansion :=
  .bind (Finset.univ : Finset Bool) fun
    | false => Item5CarryMark.expand (D := D) (fun i : Fin (j + 1) => X.history i.val)
        (fun i => Y.history i.val) (X.source j) (Y.source j) s old marked
    | true => X.expandFieldMarks Y F j s old new marked

/-- Simultaneous unmarked field reconstruction at one recursive layer. -/
theorem value_expandField (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5FiniteExpansion)
    (he : ∀ t, (earlier t).value = t.read (B.centeredPrefix F j)) :
    (B.expandField F j s earlier).value =
      (B.centeredPrefix F j).untrimmed (fun i : Fin (j + 1) => B.history i.val)
        (B.source j) (F.lattice j) (B.paired j) s.word s.degree s.legs s.positions := by
  simp only [expandField, Item5FiniteExpansion.value_bind, Fintype.sum_bool,
    Item5CarryPart.value_expand _ _ _ _ _ (he s), B.value_expandFieldRows F j s earlier he,
    s.sum_exteriorProbe]
  rcases s with ⟨e, n, a, x⟩
  cases e <;> exact add_comm _ _

/-- The grouped marks reassemble as the signed field difference at the same
coefficient, on both the ordinary and positive allocated words. -/
theorem value_expandFieldChange (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5FiniteExpansion)
    (ho : ∀ t, (old t).value = t.read (X.centeredPrefix F j))
    (hn : ∀ t, (new t).value = t.read (Y.centeredPrefix F j))
    (hm : ∀ t, (marked t).value = t.read (Y.centeredPrefix F j) - t.read (X.centeredPrefix F j)) :
    (X.expandFieldChange Y F j s old new marked).value =
      (Y.centeredPrefix F j).untrimmed (fun i : Fin (j + 1) => Y.history i.val)
        (Y.source j) (F.lattice j) (Y.paired j) s.word s.degree s.legs s.positions -
      (X.centeredPrefix F j).untrimmed (fun i : Fin (j + 1) => X.history i.val)
        (X.source j) (F.lattice j) (X.paired j) s.word s.degree s.legs s.positions := by
  simp only [expandFieldChange, Item5FiniteExpansion.value_bind, Fintype.sum_bool,
    Item5CarryMark.value_expand _ _ _ _ _ _ _ _ _ (ho s) (hm s),
    X.value_expandFieldMarks Y F j s old new marked ho hn hm, s.sum_exteriorProbe]
  rcases s with ⟨e, n, a, x⟩
  cases e with
  | nil =>
    rw [Item5CenteredState.untrimmed, Item5CenteredState.untrimmed]
    have h := congrArg (fun K : JetKernel D.p => K.value n a x)
      ((X.centeredPrefix F j).ordinaryField_sub_eq_centeredChange (j := j) (Y.centeredPrefix F j)
        (fun i => X.history i.val) (fun i => Y.history i.val) (X.source j) (Y.source j)
        (F.lattice j) (X.paired j) (Y.paired j))
    simp only [JetKernel.add, JetKernel.smul, neg_one_mul, sub_eq_add_neg] at h ⊢
    exact (add_comm _ _).trans h.symm
  | cons e es =>
    simp only [Item5CenteredState.untrimmed, Item5CenteredState.field,
      Item5CenteredState.unalternatedChange_eq_sub, sourceRGRawSub, jetKernelOneStepAlternating,
      Finset.sum_sub_distrib, mul_sub]
    ring

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
