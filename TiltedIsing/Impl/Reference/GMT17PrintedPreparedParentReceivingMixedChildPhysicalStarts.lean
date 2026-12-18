-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRestore
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # Both physical starts in a prepared inherited child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private def childPhysicalStart (b : Fin 2) : Position := ((b.val : ℤ), 0)

private theorem childPhysicalStart_add (b : Fin 2) (t : Position) :
    preparedParentCellAnchorEquiv (b, t) = childPhysicalStart b + chartCellDisplacement t := by
  change chartCellDisplacement t + (((b.val % 2 : ℕ) : ℤ), 0) = _
  rw [Nat.mod_eq_of_lt b.isLt, add_comm]
  rfl

/-- The actual inherited-child coefficient sums both physical starts.
Keeping the two coefficients distinct accounts for their respective
Majorana phases, fractional sites, and sampled cell translations. -/
theorem printedPreparedInheritedChildCoefficient_hasSum_physical
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (n : ℕ)
    (α : Fin (n + 1) → Fin 4) (x : Fin (n + 1) → Position) :
    HasSum (fun v : PrintedPreparedChildSector a j s w z (.inr τ) n × Position =>
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
        α v.1.val.2.coefficient v.2 x)
      ((printedPreparedChildCoefficient D a j s w z (.inr τ) n 0 α (fun i => x i.succ - x 0) +
        printedPreparedChildCoefficient D a j s w z (.inr τ) n (1, 0) α
          (fun i => x i.succ - x 0)) *
        renormalizedLatticeCharacter
          (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) (x 0)) := by
  let P := PrintedPreparedChildSector a j s w z (.inr τ) n
  let y (i : Fin n) := x i.succ - x 0
  let χ := renormalizedLatticeCharacter
    (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) (x 0)
  let f (v : P × Position) :=
    printedPreparedUnpinnedPointRow D (j + 1)
      (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
      α v.1.val.2.coefficient v.2 x
  let F (b : Fin 2) (v : P × Position) :=
    f (v.1, childPhysicalStart b + chartCellDisplacement v.2)
  let C (b : Fin 2) := printedPreparedChildCoefficient D a j s w z (.inr τ) n
    (childPhysicalStart b) α y * χ
  have h (b : Fin 2) : HasSum (F b) (C b) :=
    printedPreparedChildCoefficient_hasSum_unpinned D a j s hZ hD w z (.inr τ)
      n (childPhysicalStart b) α x
  let e : (Fin 2 × (P × Position)) ≃ P × Position :=
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodComm (Fin 2) P).prodCongr (Equiv.refl _))).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl P).prodCongr preparedParentCellAnchorEquiv))
  have hf : Summable (fun v : Fin 2 × (P × Position) => F v.1 v.2) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun b => (h b).summable.norm, (hasSum_fintype _).summable⟩
  have hval : HasSum (fun v : Fin 2 × (P × Position) => F v.1 v.2) (∑ b, C b) :=
    (hf.hasSum.prod_fiberwise h).unique (hasSum_fintype C) ▸ hf.hasSum
  have he : HasSum (f ∘ e) (∑ b, C b) := hval.congr_fun fun v => by
    change f (v.2.1, preparedParentCellAnchorEquiv (v.1, v.2.2)) =
      f (v.2.1, childPhysicalStart v.1 + chartCellDisplacement v.2.2)
    rw [childPhysicalStart_add]
  have H := e.hasSum_iff.mp he
  have hzero : childPhysicalStart 0 = 0 := rfl
  have hone : childPhysicalStart 1 = (1, 0) := rfl
  simpa only [C, y, χ, Fin.sum_univ_two, hzero, hone, ← add_mul] using H

end TiltedIsing.Impl.Reference.GMT17Printed
