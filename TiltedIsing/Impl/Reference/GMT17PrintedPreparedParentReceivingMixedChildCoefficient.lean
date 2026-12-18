-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
import Mathlib.Tactic

/-! # Ordered coefficients of the sampled prepared children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- Original prepared child points at a specified number of legs. -/
abbrev PrintedPreparedChildSector (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (t : Unit ⊕ ShellTree j) (n : ℕ) :=
  {p : PrintedPreparedBranchPoint a j s w z t // 2 * (branchPointDegree p + 1) = n + 1}

/-- A fixed-leg sector of the actual prepared child, sampled on one
checkerboard coset. The order is inherited from the original word. -/
@[expose] noncomputable def printedPreparedChildCoefficientRow
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (t : Unit ⊕ ShellTree j) (n : ℕ) (start : Position) (α : Fin (n + 1) → Fin 4)
    (p : PrintedPreparedChildSector a j s w z t n × (Position × (Fin n → Position))) : ℂ :=
  printedPreparedPinnedPointRow D (j + 1) start
    (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i))
    α p.1.val.2.coefficient p.2

/-- The relative coefficient of an actual prepared child before
antisymmetrizing. Sum the original points and the common cell
translation while retaining all relative sample positions. -/
@[expose] noncomputable def printedPreparedChildCoefficient
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (t : Unit ⊕ ShellTree j) (n : ℕ) (start : Position) (α : Fin (n + 1) → Fin 4)
    (x : Fin n → Position) : ℂ :=
  ∑' (v : PrintedPreparedChildSector a j s w z t n × Position),
    printedPreparedChildCoefficientRow D a j s w z t n start α (v.1, (v.2, x))

private theorem childSector_pointMass (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (n : ℕ) :
    Summable (fun p : PrintedPreparedChildSector a j s w z t n => ‖p.val.2.coefficient‖) := by
  have h : Summable (fun p : PrintedPreparedBranchPoint a j s w z t => ‖p.2.coefficient‖) := by
    rcases t with ⟨⟩ | τ
    · change Summable (fun p : Σ _ : Unit, TreeWordPointIndex (localWord w 0) =>
        ‖p.2.coefficient‖)
      exact (hasSum_fintype _).summable
    · exact τ.preparedPointCoefficient_summable a j s hZ hD z 0
  exact h.comp_injective Subtype.val_injective

/-- At every degree the signed coefficient from the actual original
prepared words has absolutely summable relative position mass.
The displayed absolute sum includes the original point choices as
well as the common cell translation. -/
theorem printedPreparedChildCoefficient_summable
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (n : ℕ) (start : Position)
    (α : Fin (n + 1) → Fin 4) :
    Summable (fun v : PrintedPreparedChildSector a j s w z t n × (Position × (Fin n → Position)) =>
      ‖printedPreparedChildCoefficientRow D a j s w z t n start α v‖) ∧
    Summable (fun x => ∑' v : PrintedPreparedChildSector a j s w z t n × Position,
      ‖printedPreparedChildCoefficientRow D a j s w z t n start α (v.1, (v.2, x))‖) ∧
    Summable (fun x => ‖printedPreparedChildCoefficient D a j s w z t n start α x‖) := by
  let P := PrintedPreparedChildSector a j s w z t n
  let f := printedPreparedChildCoefficientRow D a j s w z t n start α
  let e : (Fin n → Position) × (P × Position) ≃ P × (Position × (Fin n → Position)) :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)
  have h := printedPreparedPinnedPointRow_summable_of_pointMass D (j + 1) start
    (fun (p : P) i => branchPointLeg p.val (Fin.cast p.property.symm i))
    α (fun p => p.val.2.coefficient) (childSector_pointMass a j s hZ hD w z t n)
  have h' : Summable (fun v : (Fin n → Position) × (P × Position) =>
      ‖f (v.2.1, (v.2.2, v.1))‖) := h.comp_injective e.injective
  have hs := h'.prod
  refine ⟨h, hs, hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)⟩
  exact norm_tsum_le_tsum_norm (h'.prod_factor x)

/-- The same coefficient can be computed by summing the anchor inside
each original point fibre. This is the point-first to position-first
interchange for one assembled prepared child. -/
theorem printedPreparedChildCoefficient_hasSum_points
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (n : ℕ) (start : Position)
    (α : Fin (n + 1) → Fin 4) (x : Fin n → Position) :
    HasSum (fun p : PrintedPreparedChildSector a j s w z t n =>
      ∑' y : Position, printedPreparedChildCoefficientRow D a j s w z t n start α (p, (y, x)))
      (printedPreparedChildCoefficient D a j s w z t n start α x) := by
  let P := PrintedPreparedChildSector a j s w z t n
  let f := printedPreparedChildCoefficientRow D a j s w z t n start α
  have h := (printedPreparedChildCoefficient_summable D a j s hZ hD w z t n start α).1
  have h' : Summable (fun v : P × Position => ‖f (v.1, (v.2, x))‖) :=
    h.comp_injective (fun _ _ hv =>
      congrArg (fun q : P × (Position × (Fin n → Position)) => (q.1, q.2.1)) hv)
  exact h'.of_norm.hasSum.prod_fiberwise fun p => (h'.of_norm.prod_factor p).hasSum

end TiltedIsing.Impl.Reference.GMT17Printed
