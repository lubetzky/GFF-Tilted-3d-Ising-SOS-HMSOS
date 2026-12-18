-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedIntegratedParentTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedInheritedTopReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTreeBoundaryReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedIntegratedParentTest
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementWeights
import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
import Mathlib.Tactic

/-! # Replacing a reflected inherited top child in the signed parent test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- At any guarded positive-shell receiving test, reflection of the
actual prepared top child can be performed by reindexing its inherited
placement. Its translation sum retains the complete signed parent
response and the quadratic remainder. -/
theorem printedPreparedTopWords_horizontal_positiveBranch_hasSum
    (J : ℕ) (hJ : 1 ≤ J) (a w z : ℝ) (hD : dressingDefined J z)
    (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    {s n d : ℕ} {degree : Fin (n + 2) → ℕ}
    (r : Fin (n + 2)) (v : PlaneSlot degree → Leg) (q : Probe (J + 1) (2 * (d + 1)))
    (E : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, E⟩) :
    let P (p' : ShellTree.Positions 0 ⟨s, E⟩) (x : Position) :=
      ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ x p'
    let R := secondChildTranslationMultilinear (degree r) (printedPositiveParentPointChildTest J z r v q) 0
    ∃ L : ℂ,
      HasSum (fun x : Position => TreeWords.response
        (((P p x).map printedHorizontalWord).flatMap (prepareWord z)) (degree r) R) L ∧
      HasSum (fun x : Position => TreeWords.response
        ((P (printedHorizontalTopPlacement E p) x).flatMap (prepareWord z)) (degree r) R) L :=
  printedPreparedTopWords_horizontal_translated_hasSum_of_slices a w z E p _
    (printedPositiveParentPointChildTest_permute J z hz r v q)
    (printedPositiveParentPointChildTest_translated_summable J z hD hZ r v q)
    (fun hr u hu => printedPositiveParentPointChildTest_mixed_hasSum_zero J hJ z hz r hr v q u hu)

/-- Remove a common translation by fixing the named child at zero. -/
@[expose] def relativeTranslationsAt {n : ℕ} (r : Fin (n + 1)) :
    (Fin n → Position) ≃ {y : Fin (n + 1) → Position // y r = 0} := by
  let extend (x : Fin n → Position) : Fin (n + 1) → Position :=
    Fin.cases (motive := fun _ => Position) 0 x
  refine
    ⟨fun x => ⟨fun i => extend x i - extend x r, sub_self (extend x r)⟩,
      fun y i => y.val i.succ - y.val 0, ?_, ?_⟩
  · intro x
    funext i
    change x i - extend x r - (0 - extend x r) = x i
    abel
  · intro y
    apply Subtype.ext
    let x (i : Fin n) := y.val i.succ - y.val 0
    change (fun i => extend x i - extend x r) = y.val
    have h : extend x = fun i => y.val i - y.val 0 := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (sub_self _).symm
    rw [h]
    funext i
    change y.val i - y.val 0 - (y.val r - y.val 0) = y.val i
    rw [y.property]
    abel

/-- Index the positioned children relative to an arbitrary fixed parent
child. No internal positions or vertex indices change. -/
@[expose] def childPositionsEquivAt {n : ℕ} (P : Fin (n + 1) → Type) (r : Fin (n + 1)) :
    ChildPositions P ≃ {y : Fin (n + 1) → Position // y r = 0} × (∀ i, P i) :=
  (childPositionsEquiv P).trans ((relativeTranslationsAt r).prodCongr (Equiv.refl _))

/-- The signed placement sum of a printed branch can hold any one
child's translation fixed. This gives the receiving translation a
free index even when the inherited child is the original anchor in
(6.64), p. 61. D4 gives the absolute majorant for the reindexed family. -/
theorem printedBranchPlacement_hasSum_at_childAnchor (a : ℝ) {j d n : ℕ}
    (s : ShellHistory (j + 1)) (cs : Fin (n + 2) → Unit ⊕ ShellTree j)
    (r : Fin (n + 2)) (q : Probe (j + 2) (2 * (d + 1)))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2) :
    let τ : ShellTree (j + 1) := .inr ⟨n, cs⟩
    let P (i : Fin (n + 2)) : Type := match cs i with
      | .inl _ => Unit
      | .inr u => u.Positions j
    let e := childPositionsEquivAt P r
    HasSum (fun v : {y : Fin (n + 2) → Position // y r = 0} × (∀ i, P i) =>
      torusPairing q ((τ.words a (j + 1) s (v.1.val 0) (e.symm v)).symbol d q.color))
      (Functional.treeValue a (j + 1) s d (.inr τ) q) := by
  intro τ P e
  have h : HasSum (placedTreeTest a (j + 1) s d (.inr τ) q)
      (Functional.treeValue a (j + 1) s d (.inr τ) q) :=
    (treeValue_iff_hasSum_placedTreeTest.mp (Functional.treeValue_correct hZ hD)).2
  have H' : HasSum (placedTreeTest a (j + 1) s d (.inr τ) q ∘ e.symm)
      (Functional.treeValue a (j + 1) s d (.inr τ) q) :=
    e.symm.hasSum_iff.mpr h
  refine H'.congr_fun fun v => ?_
  have H := printedPlacedTree_torusPairing_translate a (j + 1) d s τ (e.symm v) 0 (v.1.val 0) q
  change torusPairing q ((τ.words a (j + 1) s (v.1.val 0) (e.symm v)).symbol d q.color) =
    torusPairing q ((τ.words a (j + 1) s 0 (e.symm v)).symbol d q.color)
  simpa only [zero_add] using H

end TiltedIsing.Impl.Reference.GMT17Printed
