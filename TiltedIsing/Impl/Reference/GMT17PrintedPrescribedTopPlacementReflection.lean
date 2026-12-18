-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBareReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBareReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingAlternatingContraction
import TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Reflection of the original relative placements at the top shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Reflect all bare endpoints, keeping the first endpoint as the
placement anchor. Each relative coordinate gains its own contour shift
minus the first contour's shift. -/
@[expose] def printedHorizontalTopPlacement {s : ℕ} (E : Fin (s + 1) → BareEndpoint) :
    Equiv.Perm (ChildPositions (fun _ : Fin (s + 1) => Unit)) := by
  let f : ChildPositions (fun _ : Fin (s + 1) => Unit) →
      ChildPositions (fun _ : Fin (s + 1) => Unit) := fun p =>
    (p.1, fun i => (reflectY (p.2 i).1 + ((E i.succ).horizontalShift - (E 0).horizontalShift), (p.2 i).2))
  have h (e : BareEndpoint) : reflectY e.horizontalShift = -e.horizontalShift := by
    cases e with
    | plaquette => decide
    | contour b k =>
      cases b <;> apply Prod.ext <;> simp [BareEndpoint.horizontalShift, reflectY]
  refine ⟨f, f, ?_, ?_⟩ <;> intro p <;> apply Prod.ext
  all_goals first | rfl | (funext i; apply Prod.ext; swap; rfl)
  all_goals
    change reflectY (reflectY (p.2 i).1 + _) + _ = (p.2 i).1
    have hsub (x y : Position) : reflectY (x - y) = reflectY x - reflectY y := by
      apply Prod.ext <;> simp [reflectY, sub_eq_add_neg, add_comm]
    rw [reflectY_add, hsub, h, h,
      show reflectY (reflectY (p.2 i).1) = (p.2 i).1 by simp [reflectY]]
    abel

private theorem printedTop_reflectedAnchors {s : ℕ} (E : Fin (s + 1) → BareEndpoint)
    (x : Position) (p : ChildPositions (fun _ : Fin (s + 1) => Unit)) (i : Fin (s + 1)) :
    let anchor (y : Position) (q : ChildPositions (fun _ : Fin (s + 1) => Unit)) :
        Fin (s + 1) → Position :=
      Fin.cases (motive := fun _ => Position) y (fun k => y + (q.2 k).1)
    anchor (reflectY x + (E 0).horizontalShift) (printedHorizontalTopPlacement E p) i =
      reflectY (anchor x p i) + (E i).horizontalShift := by
  intro anchor
  refine Fin.cases rfl (fun k => ?_) i
  change (reflectY x + (E 0).horizontalShift) +
      (reflectY (p.2 k).1 + ((E k.succ).horizontalShift - (E 0).horizontalShift)) =
    reflectY (x + (p.2 k).1) + (E k.succ).horizontalShift
  rw [reflectY_add]
  abel

/-- At a fixed top placement the signed output after reflection agrees
with the output at the reflected relative placement and reflected first
anchor. The shuffle signs of the changed bare slots are included in
the signed fast contraction. -/
theorem printedTopWords_horizontal_response (a w : ℝ) {s d : ℕ}
    (E : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, E⟩) (x : Position)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    TreeWords.response
      ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ x p).map printedHorizontalWord)
      d R.toMultilinearMap =
    (ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩
      (reflectY x + (E 0).horizontalShift) (printedHorizontalTopPlacement E p)).response
      d R.toMultilinearMap := by
  classical
  let p' : ShellTree.Positions 0 ⟨s, E⟩ := printedHorizontalTopPlacement E p
  let x' := reflectY x + (E 0).horizontalShift
  let A (y : Position) (q : ShellTree.Positions 0 ⟨s, E⟩) (i : Fin (s + 1)) :=
    Fin.cases (motive := fun _ => Position) y (fun k => y + (q.2 k).1) i
  let M (y : Position) (q : ShellTree.Positions 0 ⟨s, E⟩) (i : Fin (s + 1)) : WeightedWord :=
    ⟨(E i).degree, ⟨(E i).activity a, fun b => bareFieldAt (A y q i + (E i).sites b)⟩⟩
  have hw (y : Position) (q : ShellTree.Positions 0 ⟨s, E⟩) :
      ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ y q =
        (if s = 0 then (E 0).words a y else []) ++ contractFastWords 0 0 (M y q) := by
    let Q (i : Fin (s + 1)) := (E i).words a (A y q i)
    have he (i : Fin (s + 1)) : Q i = [M y q i] := rfl
    have hQ : Fin.cases ((E 0).words a y) (fun k => (E k.succ).words a (y + (q.2 k).1)) = Q := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [ShellTree.words, placedChildren, hQ, contractChildren]
    congr 1
    rw [show Q = (fun i => [M y q i]) from funext he]
    exact contractFastChildren_singletons 0 0 _
  change TreeWords.response
    ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ x p).map printedHorizontalWord)
    d R.toMultilinearMap = (ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ x' p').response
    d R.toMultilinearMap
  rw [hw x p, hw x' p', List.map_append, treeWords_response_append, treeWords_response_append]
  congr 1
  · split_ifs
    · by_cases hd : (E 0).degree = d
      · subst d
        exact printedBareEndpoint_horizontal_response a (E 0) x R
      · simp [BareEndpoint.words, printedHorizontalWord, TreeWords.response, hd]
    · rfl
  · rw [← printedHorizontalWord_contractFastWords 0 (by norm_num : |(0 : ℝ)| < 1)]
    let degree (i : Fin (s + 1)) := (E i).degree
    let F (b : PlaneSlot degree) := (M x' p' b.1).2.field b.2
    let σ (i : Fin (s + 1)) := (E i).horizontalSlots
    have hF (b : PlaneSlot degree) :
        printedHorizontalField ((M x p b.1).2.field b.2) = (F ∘ Equiv.sigmaCongrRight σ) b := by
      change printedHorizontalField (bareFieldAt (A x p b.1 + (E b.1).sites b.2)) =
        bareFieldAt (A x' p' b.1 + (E b.1).sites ((E b.1).horizontalSlots b.2))
      have ha : A x' p' b.1 = reflectY (A x p b.1) + (E b.1).horizontalShift :=
        printedTop_reflectedAnchors E x p b.1
      rw [printedHorizontalField_bareFieldAt, BareEndpoint.horizontal_sites, ha]
    rw [contractFastWords_response_map, contractFastWords_response_map]
    change (∏ i, star ((E i).activity a)) *
        fastResponseMap 0 0 degree R.toMultilinearMap
          (fun b => printedHorizontalField ((M x p b.1).2.field b.2)) =
      (∏ i, (E i).activity a) * fastResponseMap 0 0 degree R.toMultilinearMap F
    rw [funext hF, fastResponseMap_permute 0 0 (by norm_num) R F σ, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => BareEndpoint.horizontal_weight a (E i)

end TiltedIsing.Impl.Reference.GMT17Printed
