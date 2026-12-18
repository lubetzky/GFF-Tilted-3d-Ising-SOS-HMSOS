-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickEnvelopeRows

/-! # Read the original bilinear numerator from both Wick arity classes -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

/-- The unsplit marked field mass partitions into the actual unary and
branching sums with identical occurrence filters and segment weights.
The equality holds for every sector and applies to a singleton bilinear
before multiplying by its outgoing divisor. -/
theorem sourceFieldMarksAtPin_eq_unary_add_branch {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    (κ b τ : ℝ) (m : ℕ) (u : Pt) (keep : List (Option ℕ) → Prop) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let N (p : Item5RemainderSlot) :=
      (X.addressFieldMarks Y j p (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j)).cutoffMass F w
    item5SourceAddressMassAtPin N κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) m u =
      X.sourceWickMarkMassAtPin Y F j true κ b τ m u keep +
      X.sourceWickMarkMassAtPin Y F j false κ b τ m u keep := by
  intro w N
  simp only [sourceWickMarkMassAtPin_eq_addressMass]
  have hrow (p : Item5RemainderSlot) : N p =
      (X.sourceWickAddresses Y j true p).cutoffMass F w +
      (X.sourceWickAddresses Y j false p).cutoffMass F w := by
    simp only [N, addressFieldMarks, sourceWickAddresses, Item5AddressFamily.cutoffMass_bind,
      Item5AddressFamily.cutoffMass_scale, ← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_congr rfl
    intro π _
    apply congrArg (_ * ·)
    let Z := Item5FieldRootAddress.window (e := (p.exteriorProbe D π).slot.word)
      D j (F.1.lattice j) (p.exteriorProbe D π).slot.positions
    let unary (i : Item5FieldRootAddress (p.exteriorProbe D π).slot.degree
        (p.exteriorProbe D π).slot.word) : Prop := i.1.siblings = 0
    have ht (i : Item5FieldRootAddress (p.exteriorProbe D π).slot.degree (p.exteriorProbe D π).slot.word) :
        (decide (i.1.siblings = 0) = true) = unary i := decide_eq_true_eq
    have hf (i : Item5FieldRootAddress (p.exteriorProbe D π).slot.degree (p.exteriorProbe D π).slot.word) :
        (decide (i.1.siblings = 0) = false) = ¬ unary i := propext decide_eq_false_iff_not
    simp only [ht, hf]
    exact (Finset.sum_filter_add_sum_filter_not Z unary _).symm
  simp only [item5SourceAddressMassAtPin, hrow, mul_add, ENNReal.tsum_add] <;> rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
