-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildPhysicalStarts
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Assemble the children at a fixed signed branching occurrence row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem hasSum_ordered_product {r : ℕ} {I : Fin r → Type*}
    (F : ∀ i, I i → ℂ) (L : Fin r → ℂ) (h : ∀ i, HasSum (F i) (L i)) :
    HasSum (fun p : ∀ i, I i => ∏ i, F i (p i)) (∏ i, L i) := by
  induction r with
  | zero =>
    letI : Fintype (∀ i : Fin 0, I i) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    simpa using (hasSum_fintype (fun p : ∀ i : Fin 0, I i => ∏ i, F i (p i)))
  | succ r ih =>
    let F' (p : ∀ i : Fin r, I i.succ) := ∏ i, F i.succ (p i)
    have ht := ih (fun i => F i.succ) (fun i => L i.succ) (fun i => h i.succ)
    have hp : HasSum (fun p : I 0 × (∀ i : Fin r, I i.succ) => F 0 p.1 * F' p.2)
        (L 0 * ∏ i : Fin r, L i.succ) :=
      (h 0).mul ht (summable_mul_of_summable_norm (h 0).summable.norm ht.summable.norm)
    let E : (∀ i, I i) ≃ (I 0 × (∀ i : Fin r, I i.succ)) := (Fin.consEquiv I).symm
    rw [Fin.prod_univ_succ]
    refine (E.hasSum_iff.mpr hp).congr_fun ?_
    intro v
    rw [Fin.prod_univ_succ]
    rfl

/-- At fixed ordered sampled sites, the original point and physical
start sums assemble the child coefficients inside the same parent
row. The scalar multiplier retains the signed replica moment and the
test packets at those fixed sites. Fresh endpoints use the even
start with multiplicity two. Each inherited child uses both distinct
checkerboard starts. -/
theorem printedPreparedSampledBranch_hasSum_childCoefficients {r : ℕ}
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (α : ∀ i, Fin (n i + 1) → Fin 4)
    (x : ∀ i, Fin (n i + 1) → Position) (parent : ℂ) :
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i) × Position
    let U (i : Fin r) (v : P i) :=
      (if (children i).isLeft then 2 else 1) *
        printedPreparedUnpinnedPointRow D (j + 1)
          (fun k => branchPointLeg v.1.val (Fin.cast v.1.property.symm k))
          (α i) v.1.val.2.coefficient
          (if (children i).isLeft then chartCellDisplacement v.2 else v.2) (x i)
    let C (i : Fin r) (start : Position) := printedPreparedChildCoefficient D a j s w z
      (children i) (n i) start (α i) (fun k => x i k.succ - x i 0)
    let χ (i : Fin r) := renormalizedLatticeCharacter
      (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (x i 0)
    HasSum (fun p : ∀ i, P i => parent * ∏ i, U i (p i))
      (parent * ∏ i, (if (children i).isLeft then 2 * C i 0 else C i 0 + C i (1, 0)) * χ i) := by
  intro P U C χ
  apply HasSum.mul_left
  apply hasSum_ordered_product
  intro i
  dsimp only [P, U, C, χ]
  cases he : children i with
  | inl v =>
    have h := (printedPreparedChildCoefficient_hasSum_unpinned D a j s hZ hD
      w z (.inl v) (n i) 0 (α i) (x i)).mul_left (2 : ℂ)
    simpa only [Sum.isLeft_inl, ite_true, zero_add, mul_assoc] using h
  | inr τ =>
    have h := printedPreparedInheritedChildCoefficient_hasSum_physical D a j s hZ hD
      w z τ (n i) (α i) (x i)
    simpa only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, one_mul] using h

end TiltedIsing.Impl.Reference.GMT17Printed
