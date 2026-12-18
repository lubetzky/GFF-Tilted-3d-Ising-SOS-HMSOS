-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedStep

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchWindow

/-! # Exact arity decomposition of the unchanged ordinary cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Restrict the original ordinary Wick family to a fixed number of
siblings. Zero siblings is the unary term. -/
@[expose] noncomputable def ordinaryUnchangedWickMassAtArity (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j r : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let H : Hist j := fun k => X.history k.val
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  Item5OrdinaryRow.mass (fun v => ∑ π : Equiv.Perm (Fin v.slot.degree),
    let p := v.slot.exteriorProbe D π
    ‖p.weight‖ₑ * ∑ i ∈ ((Item5UnmarkedFieldAddress.window (e := p.slot.word) D j
      (F.1.lattice j) p.slot.positions).filter fun i => i.1.siblings = r),
      (i.2.addressChildren (D := D) H (X.source j) i.1.datum.mask (X.paired j).value
        (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
        (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
        (X.addressRemainder j)).cutoffMass F w) κ b
            (infraredScale D.shell j) (infraredScale D.shell (j + 1))

/-- Every unchanged ordinary Wick occurrence lies in exactly one
arity on the original cutoff. The exterior permutation, child
selection, and tagged weight all remain part of the same sum. -/
theorem ordinaryUnchangedWickMass_eq_tsum_arity (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Item5OrdinaryRow.mass (fun v =>
      (X.addressFieldRows j v.slot (X.addressRemainder j)).cutoffMass F w)
        κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) =
      ∑' r, X.ordinaryUnchangedWickMassAtArity F j r κ b τ keep := by
  classical
  intro w
  unfold ordinaryUnchangedWickMassAtArity
  rw [← mass_tsum]
  apply congrArg (fun A => Item5OrdinaryRow.mass A κ b (infraredScale D.shell j)
    (infraredScale D.shell (j + 1)))
  funext v
  simp only [addressFieldRows, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro π _
  let p := v.slot.exteriorProbe D π
  let W := Item5UnmarkedFieldAddress.window (e := p.slot.word) D j (F.1.lattice j) p.slot.positions
  let A (i : Item5UnmarkedFieldAddress p.slot.degree p.slot.word) :=
    (i.2.addressChildren (D := D) (j := j) (fun k => X.history k.val)
      (X.source j) i.1.datum.mask (X.paired j).value
      (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
      (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
      (X.addressRemainder j)).cutoffMass F w
  change ‖p.weight‖ₑ * (∑ i ∈ W, A i) =
    ∑' r, ‖p.weight‖ₑ * (∑ i ∈ W.filter (fun i => i.1.siblings = r), A i)
  rw [ENNReal.tsum_mul_left]
  congr 1
  simp only [Finset.sum_filter]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro i _
  rw [tsum_eq_single i.1.siblings]
  · exact (ite_eq_left rfl).symm
  · intro r hr
    exact ite_eq_right (Ne.symm hr)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
