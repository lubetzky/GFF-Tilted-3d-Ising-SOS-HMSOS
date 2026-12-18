-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefixChange
import Mathlib.Tactic

/-! # The ordinary and positive words on a simultaneous finite cutoff -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The same finite degree, colour and placement windows serve the
ordinary and sourced words. The ordinary input and its sine
readout use the closed anchored position window. -/
structure Item5JointWindow where
  lattice : ℕ → LatticeWindow
  ordinary : ℕ → (n : ℕ) → Finset (RGAnchoredPositionTuple n)
  ordinary_closed : ∀ j, PlaneClosed (ordinary j)
  sourceTrim : ℕ → Item5SamplingWindow

/-- Keep the full irrelevant carry. On the low-degree input stencils of
the ordinary trim, use the finite anchored-position mask. This also
cuts off the readout used for the sine subtraction. -/
noncomputable def KernelChart.item5FiniteOrdinaryTrim (D : KernelChart)
    (F : Item5JointWindow) (j : ℕ) (K : JetKernel D.p) : JetKernel D.p :=
  let L := planeWindowMask (F.ordinary_closed j) K
  K.retainIrrelevant.add ((D.rem (j + 1) L).add (L.retainIrrelevant.smul (-1)))

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Ordinary part of the simultaneous finite prefix. The trim and
prescribed local insertion occupy the production positions. -/
noncomputable def jointFiniteOrdinary (B : Item5PrimitivePrefix D) (F : Item5JointWindow) :
    ℕ → JetKernel D.p
  | 0 => B.ordinary
  | j + 1 =>
    let h : Hist j := fun i => B.history i.val
    let h' : Hist (j + 1) := fun i => B.history i.val
    let K := item5FiniteOrdinaryStep (F.lattice j) (B.paired j)
      (D.input h (jointFiniteOrdinary B F j))
    (D.oldLocal h').add (D.item5FiniteOrdinaryTrim F j K)

/-- Both ordinary and positive-source child words are propagated with
the same finite Wick windows. A positive-source word is trimmed using
the fixed source-relative sampler precisely when it is a singleton. -/
noncomputable def jointFiniteSource (B : Item5PrimitivePrefix D) (F : Item5JointWindow) :
    ℕ → PosWord → Raw
  | 0 => B.initial
  | j + 1 => fun p =>
    let h : Hist j := fun i => B.history i.val
    let U := D.sourceInput (h, B.jointFiniteOrdinary F j) (jointFiniteSource B F j) (B.source j)
    let K := item5FiniteOrderedField (F.lattice j) (B.paired j).value U (p.1 :: p.2)
    if p.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) p.1 K else K

/-- The prepared finite input can be used by field, vacuum and source
readout observations at the same shell. -/
noncomputable def jointFiniteInput (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) : SourceWord → Raw :=
  D.sourceInput (j := j) ((fun i => B.history i.val), B.jointFiniteOrdinary F j)
    (B.jointFiniteSource F j) (B.source j)

/-- The terminal ordinary cursor includes the current normalization and
the next local insertion. -/
theorem replaceBefore_jointFiniteOrdinary (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    {t j : ℕ} (hj : j < t) :
    (X.replaceBefore Y t).jointFiniteOrdinary F j = Y.jointFiniteOrdinary F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh (k : ℕ) (hk : k < t) : (X.replaceBefore Y t).history k = Y.history k :=
      ite_eq_left hk
    have h₀ : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
        fun i => Y.history i.val := by
      funext i
      exact hh _ (by have hi := i.isLt; omega)
    have h₁ : (fun i : Fin (j + 1 + 1) => (X.replaceBefore Y t).history i.val) =
        fun i => Y.history i.val := by
      funext i
      exact hh _ (by have hi := i.isLt; omega)
    have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left (by omega)
    simp only [jointFiniteOrdinary, h₀, h₁, ih (by omega), hp]

/-- The terminal source cursor identifies every positive coefficient
with the new finite prefix, including the ordinary children. -/
theorem replaceBefore_jointFiniteSource (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    {t j : ℕ} (hj : j ≤ t) :
    (X.replaceBefore Y t).jointFiniteSource F j = Y.jointFiniteSource F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < t := Nat.lt_of_succ_le hj
    have hh : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
        fun i => Y.history i.val := by
      funext i
      exact ite_eq_left (by have hi := i.isLt; omega)
    have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left h
    have hs : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left h
    simp only [jointFiniteSource, hh, replaceBefore_jointFiniteOrdinary X Y F h, ih h.le, hp, hs]

/-- At a shell that has been switched, all prepared children have the
new value, including the normalized ordinary input of an empty subword. -/
theorem replaceBefore_jointFiniteInput (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    {t j : ℕ} (hj : j < t) :
    (X.replaceBefore Y t).jointFiniteInput F j = Y.jointFiniteInput F j := by
  have hh : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
      fun i => Y.history i.val := by
    funext i
    exact ite_eq_left (by have hi := i.isLt; omega)
  have hs : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left hj
  simp only [jointFiniteInput, hh, replaceBefore_jointFiniteOrdinary X Y F hj,
    replaceBefore_jointFiniteSource X Y F hj.le, hs]

/-- Chronological reassembly after simultaneous ordinary and sourced
truncation. The cutoff is shared by all the intermediate prefixes. -/
theorem jointFiniteSource_sub_eq_telescope (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (p : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Y.jointFiniteSource F (j + 1) p n a x - X.jointFiniteSource F (j + 1) p n a x =
      ((X.replaceBefore Y 0).jointFiniteSource F (j + 1) p n a x -
        X.jointFiniteSource F (j + 1) p n a x) +
      ∑ t ∈ Finset.range (j + 1),
        ((X.replaceBefore Y (t + 1)).jointFiniteSource F (j + 1) p n a x -
          (X.replaceBefore Y t).jointFiniteSource F (j + 1) p n a x) := by
  have h := X.replaceBefore_telescope Y j (fun B => B.jointFiniteSource F (j + 1) p n a x)
  simpa only [X.replaceBefore_jointFiniteSource Y F le_rfl] using h

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
