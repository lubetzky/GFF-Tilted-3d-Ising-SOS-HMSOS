-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5

import Mathlib.Tactic

/-! # The chronological telescope of production source prefixes

A covariance chosen at one chronological position is an independent
primitive table entry. In a mixed prefix it is not reevaluated at the
mixed history. The two endpoints recover the production pairing on
their respective histories.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Data for the chronological comparison before imposing the relation
between a chart's history and its prepared covariance table. -/
structure Item5PrimitivePrefix (D : KernelChart) extends Item5Expansion D where
  paired : ℕ → JetKernelOneStepPairingData D.p
  outgoing : ℕ → ℂ

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Supply the production covariance and reference divisor tables for a
genuine expansion. A mixed prefix switches the already evaluated outgoing
ratio, as in the independent outgoing coordinate of item 4. -/
noncomputable def ofExpansion (B : Item5Expansion D) (ref : ReferenceScalar) :
    Item5PrimitivePrefix D :=
  ⟨B, (fun j => D.pair (B.state j).1), B.outgoingRatio ref⟩

/-- Ordinary part of the mixed prefix with independent prepared
covariance table. Its trim and prescribed insertions are the production
ones. -/
noncomputable def ordinaryPrefix (B : Item5PrimitivePrefix D) : ℕ → JetKernel D.p
  | 0 => B.ordinary
  | j + 1 =>
    let h : Hist j := fun i => B.history i.val
    let B' := (jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j (D.input h (ordinaryPrefix B j))
    D.next (j := j) (fun i => B.history i.val) B'

/-- The history and ordinary kernel used to prepare the next sourced
Gaussian input. -/
noncomputable def state (B : Item5PrimitivePrefix D) (j : ℕ) : KernelState D j :=
  (fun i => B.history i.val, B.ordinaryPrefix j)

/-- The supplied covariance is used for the source recursion as well
as its ordinary input. The trim is applied only to a singleton source. -/
noncomputable def sourcePrefix (B : Item5PrimitivePrefix D) : ℕ → PosWord → Raw
  | 0 => B.initial
  | j + 1 => fun p =>
    let U := D.sourceInput (B.state j) (sourcePrefix B j) (B.source j)
    let J := orderedField (B.paired j) U (p.1 :: p.2)
    if p.2 = [] then D.sourceR (j + 1) p.1 J else J

/-- The primitive table specializing to the chart does not alter the
production ordinary prefix. -/
theorem ofExpansion_ordinaryPrefix (B : Item5Expansion D) (ref : ReferenceScalar) (j : ℕ) :
    (ofExpansion B ref).ordinaryPrefix j = D.prescribed B.ordinary B.history j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : (ofExpansion B ref).paired j =
        D.pair (j := j) (fun i => B.history i.val) := rfl
    rw [ordinaryPrefix, KernelChart.prescribed, ih, hp, KernelChart.step]
    rfl

/-- The same specialization on the actual positive-source prefix. -/
theorem ofExpansion_sourcePrefix (B : Item5Expansion D) (ref : ReferenceScalar) (j : ℕ) :
    (ofExpansion B ref).sourcePrefix j = D.sourcePrefix B.state B.initial B.source j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hs : (ofExpansion B ref).state j = B.state j := by
      unfold state Item5Expansion.state
      rw [ofExpansion_ordinaryPrefix]
      rfl
    rw [sourcePrefix, KernelChart.sourcePrefix, hs, ih]
    funext p
    rcases p with ⟨e, _ | ⟨f, fs⟩⟩ <;> rfl

/-- The endpoint has already changed. Scales strictly below the cursor
use the new history entries, source locals and prepared covariances. -/
def replaceBefore (X Y : Item5PrimitivePrefix D) (t : ℕ) : Item5PrimitivePrefix D where
  ordinary := Y.ordinary
  initial := Y.initial
  history i := if i < t then Y.history i else X.history i
  source i := if i < t then Y.source i else X.source i
  paired i := if i < t then Y.paired i else X.paired i
  outgoing i := if i < t then Y.outgoing i else X.outgoing i

/-- The chronological telescope changes the endpoint once, then the
primitive fields only on the current scale. The identity also applies
to each fixed truncation of the observation. -/
theorem replaceBefore_telescope (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (observe : Item5PrimitivePrefix D → ℂ) :
    observe (X.replaceBefore Y (j + 1)) - observe X =
      (observe (X.replaceBefore Y 0) - observe X) +
        ∑ t ∈ Finset.range (j + 1),
          (observe (X.replaceBefore Y (t + 1)) - observe (X.replaceBefore Y t)) := by
  rw [Finset.sum_range_sub (fun t => observe (X.replaceBefore Y t)) (j + 1)]
  ring

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
