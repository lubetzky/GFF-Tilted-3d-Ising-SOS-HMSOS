-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prefix

import Mathlib.Tactic

/-! # Causal identification of the chronological telescope endpoints -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The two consecutive tables may differ at the cursor only. -/
theorem replaceBefore_step_eq_of_ne (X Y : Item5PrimitivePrefix D) (t i : ℕ) (hi : i ≠ t) :
    let old := X.replaceBefore Y t
    let new := X.replaceBefore Y (t + 1)
    old.history i = new.history i ∧ old.source i = new.source i ∧
      old.paired i = new.paired i ∧ old.outgoing i = new.outgoing i := by
  have h : i < t + 1 ↔ i < t := by omega
  simp only [replaceBefore, h, and_self]

/-- At a visited ordinary shell, both the preparation and successor
use the new coordinates, and the current contraction uses the new
covariance. -/
theorem replaceBefore_ordinaryPrefix (X Y : Item5PrimitivePrefix D) {t j : ℕ}
    (hj : j < t) :
    (X.replaceBefore Y t).ordinaryPrefix j = Y.ordinaryPrefix j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < t := by omega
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
    have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left h
    simp only [ordinaryPrefix, h₀, h₁, ih h, hp]

private theorem replaceBefore_state (X Y : Item5PrimitivePrefix D) {t j : ℕ} (hj : j < t) :
    (X.replaceBefore Y t).state j = Y.state j := by
  simp only [state, replaceBefore_ordinaryPrefix X Y hj]
  congr 1
  funext i
  exact ite_eq_left (by have hi := i.isLt; omega)

/-- The last cursor in the telescope gives the exact new positive-source
prefix. This includes the remainder produced at the last visited shell. -/
theorem replaceBefore_sourcePrefix (X Y : Item5PrimitivePrefix D) {t j : ℕ}
    (hj : j ≤ t) :
    (X.replaceBefore Y t).sourcePrefix j = Y.sourcePrefix j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < t := Nat.lt_of_succ_le hj
    have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left h
    have hs : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left h
    simp only [sourcePrefix, replaceBefore_state X Y h, ih h.le, hp, hs]

/-- The source-prefix difference is the initial-endpoint change plus
the chronological sum at the occupied shells. -/
theorem sourcePrefix_sub_eq_telescope (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (word : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Y.sourcePrefix (j + 1) word n a x - X.sourcePrefix (j + 1) word n a x =
      ((X.replaceBefore Y 0).sourcePrefix (j + 1) word n a x -
        X.sourcePrefix (j + 1) word n a x) +
        ∑ t ∈ Finset.range (j + 1),
          ((X.replaceBefore Y (t + 1)).sourcePrefix (j + 1) word n a x -
            (X.replaceBefore Y t).sourcePrefix (j + 1) word n a x) := by
  have h := X.replaceBefore_telescope Y j (fun B => B.sourcePrefix (j + 1) word n a x)
  simpa only [replaceBefore_sourcePrefix X Y le_rfl] using h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
