-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedValences
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # The even-start identity on the actual prepared branch addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Placements below a positive-shell child, with its parent anchor fixed. -/
abbrev PrintedPreparedBranchChildPositions (j : ℕ) : Unit ⊕ ShellTree j → Type
  | .inl _ => Unit
  | .inr τ => τ.Positions j

/-- Keep the fresh word and the prepared inherited words at their original child origin. -/
@[expose] noncomputable def printedPreparedBranchChildWords
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) :
    ∀ t : Unit ⊕ ShellTree j, PrintedPreparedBranchChildPositions j t → TreeWords
  | .inl _ => fun _ => localWord w 0
  | .inr τ => fun p => (τ.words a j s 0 p).flatMap (prepareWord z)

/-- An actual child placement, word occurrence, and selection of its supported points. -/
abbrev PrintedPreparedBranchPoint
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) (t : Unit ⊕ ShellTree j) :=
  Σ p : PrintedPreparedBranchChildPositions j t,
    TreeWordPointIndex (printedPreparedBranchChildWords a j s w z t p)

/-- The degree of the selected original word. -/
@[expose] noncomputable def branchPointDegree {a w z : ℝ} {j : ℕ} {s : ShellHistory j} {t : Unit ⊕ ShellTree j}
    (p : PrintedPreparedBranchPoint a j s w z t) : ℕ :=
  ((printedPreparedBranchChildWords a j s w z t p.1).get p.2.1).1

/-- The selected point in the indicated original word slot. -/
@[expose] noncomputable def branchPointLeg {a w z : ℝ} {j : ℕ} {s : ShellHistory j} {t : Unit ⊕ ShellTree j}
    (p : PrintedPreparedBranchPoint a j s w z t) (i : Fin (2 * (branchPointDegree p + 1))) : Leg :=
  (p.2.2 i).val

private def branchPointValenceCap {j : ℕ} : Unit ⊕ ShellTree j → ℕ
  | .inl _ => 2
  | .inr τ => τ.valenceCap j

private theorem branchPoint_lt_valenceCap {a w z : ℝ} {j : ℕ} {s : ShellHistory j}
    {t : Unit ⊕ ShellTree j} (p : PrintedPreparedBranchPoint a j s w z t) :
    branchPointDegree p < branchPointValenceCap t := by
  rcases t with ⟨⟩ | τ
  · rcases p with ⟨_, ⟨i, x⟩⟩
    have hi : i = ⟨0, by change 0 < 1; decide⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
    subst i
    change 1 < 2
    decide
  · let F := (τ.words a j s 0 p.1).flatMap (prepareWord z)
    have hp : F.get p.2.1 ∈ F := List.get_mem _ _
    obtain ⟨M, hM, hP⟩ := List.mem_flatMap.mp hp
    have hd := prepareWord_mem_degree hP
    have h := τ.words_mem_valence_le a j s 0 p.1 M hM
    change (F.get p.2.1).1 < τ.valenceCap j
    omega

private theorem branchPoint_fresh_degree {a w z : ℝ} {j : ℕ} {s : ShellHistory j}
    (p : PrintedPreparedBranchPoint a j s w z (.inl ())) :
    branchPointDegree p = 1 := by
  rcases p with ⟨⟨⟩, ⟨i, x⟩⟩
  have hi : i = ⟨0, by change 0 < 1; decide⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
  subst i
  rfl

private theorem branchPoint_fresh_color {a w z : ℝ} {j : ℕ} {s : ShellHistory j}
    (p : PrintedPreparedBranchPoint a j s w z (.inl ())) :
    Function.Bijective (fun i => (branchPointLeg p i).2) := by
  rcases p with ⟨⟨⟩, ⟨i, x⟩⟩
  have hi : i = ⟨0, by change 0 < 1; decide⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
  subst i
  change Function.Bijective (fun k : Fin 4 => (x k).val.2)
  have he (k : Fin 4) : (x k).val = (0, k) := by
    have ht := (x k).property
    change (x k).val ∈ (Finsupp.single ((0 : Position), k) (1 : ℂ)).support at ht
    exact (Finsupp.mem_support_single _ _ _).mp ht |>.1
  simp only [he]
  exact Function.bijective_id

/-- In the actual positive-shell branch, the joint sum of all ordered
prepared point words and physical anchors has the even-start
representation. The valence and weight hypotheses are supplied by
the fixed-tree D4 estimates for the inherited children. -/
theorem printedPreparedBranch_hasSum_of_originalPoints_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let P := ∀ i, PrintedPreparedBranchPoint a j s w z (children i)
    let fresh := Finset.univ.filter (fun i => (children i).isLeft)
    let row (p : P) :=
      printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ) (fun i => branchPointDegree (p i))
        (fun u => (branchPointLeg (p u.1) u.2).2)
        (fun u => (branchPointLeg (p u.1) u.2).1) q
        ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient)
    HasSum (fun u : P × ((Fin (r + 1) → Position) × Position) =>
      row u.1 (Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2)))
      ((2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
        row u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)) := by
  classical
  intro P fresh row
  have hFresh (p : P) (i : Fin (r + 2)) (hi : i ∈ fresh) :
      branchPointDegree (p i) = 1 ∧ Function.Bijective (fun k => (branchPointLeg (p i) k).2) := by
    obtain ⟨⟨⟩, ht⟩ := Sum.isLeft_iff.mp (Finset.mem_filter.mp hi).2
    have h {t : Unit ⊕ ShellTree j} (pt : PrintedPreparedBranchPoint a j s w z t)
        (he : t = .inl ()) :
        branchPointDegree pt = 1 ∧ Function.Bijective (fun k => (branchPointLeg pt k).2) := by
      subst t
      exact ⟨branchPoint_fresh_degree pt, branchPoint_fresh_color pt⟩
    exact h (p i) ht
  have hmass : Summable (fun p : P =>
      ‖(((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient‖) := by
    simp only [norm_mul, norm_prod]
    exact (printedPreparedBranch_pointCoefficient_summable a j s hZ hD w z children).mul_left _
  have H := printedPreparedFreshStarts_hasSum_of_boundedPointForest_of_packet_le D (j := j + 1)
    (d := d) (Nat.succ_pos j) (z : ℂ) hz (fun p i => branchPointDegree (p i)) (fun i => branchPointValenceCap (children i))
    (fun p i => branchPoint_lt_valenceCap (p i)) fresh (fun p i hi => (hFresh p i hi).1)
    (fun p u => (branchPointLeg (p u.1) u.2).2) (fun p u => (branchPointLeg (p u.1) u.2).1)
    (fun p i hi => (hFresh p i hi).2) hjl q _ hmass
  exact H

/-- In the actual positive-shell branch, the joint sum of all ordered
prepared point words and physical anchors has the even-start
representation. The valence and weight hypotheses are supplied by
the fixed-tree D4 estimates for the inherited children. -/
theorem printedPreparedBranch_hasSum_of_originalPoints {r j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (q : Probe (j + 2) (2 * (d + 1))) :
    let P := ∀ i, PrintedPreparedBranchPoint a j s w z (children i)
    let fresh := Finset.univ.filter (fun i => (children i).isLeft)
    let row (p : P) :=
      printedPreparedPointForestRow D (z : ℂ) (fun i => branchPointDegree (p i))
        (fun u => (branchPointLeg (p u.1) u.2).2)
        (fun u => (branchPointLeg (p u.1) u.2).1) q
        ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient)
    HasSum (fun u : P × ((Fin (r + 1) → Position) × Position) =>
      row u.1 (Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2)))
      ((2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
        row u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)) :=
  printedPreparedBranch_hasSum_of_originalPoints_of_packet_le D a s hZ hD w z hz children (Nat.le_succ _) q

end TiltedIsing.Impl.Reference.GMT17Printed
