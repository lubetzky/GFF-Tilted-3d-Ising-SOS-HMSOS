-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveField
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CanonicalProbe

/-! # All-depth signed reconstruction on the common finite prefix -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- An unchanged remainder address expands all earlier occurrences, down
to the actual endpoint, through the sampler of the common chart. -/
noncomputable def expandRemainder (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ℕ → Item5RemainderSlot → Item5FiniteExpansion
  | 0, s => .single (s.read (B.centeredPrefix F 0))
  | j + 1, s =>
    .bind (s.probeWindow F j) fun i =>
      let p := s.canonicalProbe D j i
      .scale p.weight (B.expandField F j p.slot (expandRemainder B F hValid j))

/-- An unchanged recursive expansion on the common centered cutoff sums
to the actual ordinary or sourced remainder at every depth. -/
theorem value_expandRemainder (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) (s : Item5RemainderSlot) :
    (B.expandRemainder F hValid j s).value = s.read (B.centeredPrefix F j) := by
  induction j generalizing s with
  | zero => exact Item5FiniteExpansion.value_single _
  | succ j ih =>
    simp only [expandRemainder, Item5FiniteExpansion.value_bind, Item5FiniteExpansion.value_scale,
      B.value_expandField F j _ _ ih]
    exact (s.read_next_eq_sum_canonicalProbes (B.centeredPrefix F j) (fun i => B.history i.val)
      (B.source j) F (B.paired j) (hValid j)).symm

/-- On every layer the marked child descends to the previous difference,
while its siblings descend to their own unchanged expansions. -/
noncomputable def expandRemainderChange (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ℕ → Item5RemainderSlot → Item5FiniteExpansion
  | 0, s => .single (s.read (Y.centeredPrefix F 0) - s.read (X.centeredPrefix F 0))
  | j + 1, s =>
    .bind (s.probeWindow F j) fun i =>
      let p := s.canonicalProbe D j i
      .scale p.weight (X.expandFieldChange Y F j p.slot
        (X.expandRemainder F hValid j) (Y.expandRemainder F hValid j)
        (expandRemainderChange X Y F hValid j))

/-- The fully recursive signed mark family reassembles the difference
of the simultaneous finite remainders at every depth. Projection probes
are common to the two sides. -/
theorem value_expandRemainderChange (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) (s : Item5RemainderSlot) :
    (X.expandRemainderChange Y F hValid j s).value =
      s.read (Y.centeredPrefix F j) - s.read (X.centeredPrefix F j) := by
  induction j generalizing s with
  | zero => exact Item5FiniteExpansion.value_single _
  | succ j ih =>
    have hx := s.read_next_eq_sum_canonicalProbes (X.centeredPrefix F j) (fun i => X.history i.val)
      (X.source j) F (X.paired j) (hValid j)
    have hy := s.read_next_eq_sum_canonicalProbes (Y.centeredPrefix F j) (fun i => Y.history i.val)
      (Y.source j) F (Y.paired j) (hValid j)
    change _ = s.read ((Y.centeredPrefix F j).next (fun i => Y.history i.val) (Y.source j)
      F (Y.paired j)) -
        s.read ((X.centeredPrefix F j).next (fun i => X.history i.val) (X.source j) F (X.paired j))
    rw [hy, hx, ← Finset.sum_sub_distrib]
    simp only [expandRemainderChange, Item5FiniteExpansion.value_bind,
      Item5FiniteExpansion.value_scale, Item5WeightedProbe.eval, ← mul_sub,
      X.value_expandFieldChange Y F j _ _ _ _ (X.value_expandRemainder F hValid j)
        (Y.value_expandRemainder F hValid j) ih]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
