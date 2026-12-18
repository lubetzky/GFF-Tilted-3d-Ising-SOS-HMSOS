-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopSampledCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshChildValue
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshChildValue
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
import Mathlib.Tactic

/-! # The complete signed child product at fixed shell-one positions -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed sample of a fresh child uses its original point word
at the even start, with the factor for the two physical starts. -/
theorem printedPreparedSampledFresh_value_eq_signed_points (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (d : ℕ)
    (α : Fin (2 * (d + 1)) → Fin 4) (x : Fin (2 * (d + 1)) → Position) :
    let t : Unit ⊕ ShellTree j := .inl ()
    let P := PrintedPreparedChildSector a j s w z t (2 * d + 1) × Position
    (printedPreparedSampledChildKernel D a j s w z t).value
      (2 * (d + 1)) (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
        ∑' v : P, (if t.isLeft then (2 : ℂ) else 1) *
          printedPreparedUnpinnedPointRow D (j + 1)
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient
            (if t.isLeft then chartCellDisplacement v.2 else v.2) (x ∘ π) := by
  classical
  intro t P
  by_cases hd : d = 1
  swap
  · have hn : 2 * (d + 1) ≠ 4 := by omega
    have : IsEmpty P := ⟨fun v => hn (v.1.property.symm.trans
      (congrArg (fun k => 2 * (k + 1)) (branchPoint_fresh_degree v.1.val)))⟩
    rw [printedPreparedSampledFresh_value_of_degree_ne D a j s w z _ _ _ hn]
    simp
  subst d
  let E : P ≃ Position := ((freshPointEquiv a j s w z).prodCongr (Equiv.refl Position)).trans
    (Equiv.uniqueProd Position Unit)
  let V (π : Equiv.Perm (Fin 4)) (t : Position) :=
    printedPreparedUnpinnedPointRow D (j + 1) (fun i : Fin 4 => (0, i))
      (α ∘ π) w (chartCellDisplacement t) (x ∘ π)
  let f (π : Equiv.Perm (Fin 4)) (p : P) :=
    printedPreparedUnpinnedPointRow D (j + 1)
      (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i))
      (α ∘ π) p.1.val.2.coefficient (chartCellDisplacement p.2) (x ∘ π)
  have he (π) : (∑' p : P, f π p) = ∑' t, V π t := by
    refine (tsum_congr fun p => ?_).trans (E.tsum_eq (V π))
    unfold f V
    rw [(freshPoint_spec p.1.val).1]
    congr 1
    funext i
    rw [(freshPoint_spec p.1.val).2]
    rfl
  have hv := printedPreparedSampledFresh_value_four D a j s
    hZ hD w z α x
  dsimp only at hv
  rw [hv, ← printedPreparedFreshSampled_sum_permutations D j w α x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  change (2 : ℂ) * ((Equiv.Perm.sign π : ℂ) * ∑' t, V π t) =
    (Equiv.Perm.sign π : ℂ) * ∑' p : P, 2 * f π p
  rw [tsum_mul_left, he]
  ring

private theorem printedPreparedSampledTopChild_value (D : InfraredShellData)
    (a w z : ℝ) (t : Unit ⊕ ShellTree 0) (d : ℕ)
    (α : Fin (2 * (d + 1)) → Fin 4) (x : Fin (2 * (d + 1)) → Position) :
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let P := PrintedPreparedChildSector a 0 s w z t (2 * d + 1) × Position
    (printedPreparedSampledChildKernel D a 0 s w z t).value
      (2 * (d + 1)) (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
        ∑' v : P, (if t.isLeft then (2 : ℂ) else 1) *
          printedPreparedUnpinnedPointRow D 1
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient
            (if t.isLeft then chartCellDisplacement v.2 else v.2) (x ∘ π) := by
  classical
  intro s P
  rcases t with ⟨⟩ | τ
  · exact printedPreparedSampledFresh_value_eq_signed_points D a 0 s w z
      (by simp [s]) (by simp [s, dressingDefined]) d α x
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, one_mul]
    exact printedPreparedSampledTopChild_value_eq_all_charges D a (bareCoordinate a) z τ d α x

/-- A sampled child agrees with the complete signed point series at
every degree, charge word and tuple of sampled positions. -/
@[expose] def PrintedPreparedSampledChildFullCoefficient (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) (t : Unit ⊕ ShellTree j) : Prop :=
  ∀ (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (x : Fin (2 * (d + 1)) → Position),
    let P := PrintedPreparedChildSector a j s w z t (2 * d + 1) × Position
    (printedPreparedSampledChildKernel D a j s w z t).value
      (2 * (d + 1)) (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) *
        ∑' v : P, (if t.isLeft then (2 : ℂ) else 1) *
          printedPreparedUnpinnedPointRow D (j + 1)
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient
            (if t.isLeft then chartCellDisplacement v.2 else v.2) (x ∘ π)

/-- The first incoming shell has the complete coefficient for every
fresh or inherited child. -/
theorem printedPreparedSampledTopChild_fullCoefficient (D : InfraredShellData)
    (a w z : ℝ) (t : Unit ⊕ ShellTree 0) :
    PrintedPreparedSampledChildFullCoefficient D a 0 (fun _ => (bareCoordinate a, 0)) w z t :=
  printedPreparedSampledTopChild_value D a w z t

/-- At fixed incoming leg degrees, charge labels and chart positions,
the mixed child product is the signed sum over the original
child permutations. Fresh children contribute the even-coset point
series with factor two; inherited children use both physical starts.
The identity holds even when a child label word is unbalanced. -/
theorem printedPreparedMixedChildProduct_eq_signed_points_of_coefficients {r j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ)
    (trees : Fin r → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    (d : Fin r → ℕ)
    (α : ∀ i, Fin (2 * (d i + 1)) → Fin 4)
    (x : ∀ i, Fin (2 * (d i + 1)) → Position) :
    let L (i : Fin r) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (trees i) (2 * d i + 1) × Position
    (∏ i, (L i).value (2 * (d i + 1)) (fun j => (α i j, JetMultiIndex.zero)) (x i)) =
      ∑ σ : (i : Fin r) → Equiv.Perm (Fin (2 * (d i + 1))),
        (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
          ∏ i, ∑' v : P i, (if (trees i).isLeft then (2 : ℂ) else 1) *
            printedPreparedUnpinnedPointRow D (j + 1)
              (fun j => branchPointLeg v.1.val (Fin.cast v.1.property.symm j))
              (α i ∘ σ i) v.1.val.2.coefficient
              (if (trees i).isLeft then chartCellDisplacement v.2 else v.2)
              (x i ∘ σ i) := by
  classical
  intro L P
  let f (i : Fin r) (π : Equiv.Perm (Fin (2 * (d i + 1)))) :=
    ∑' v : P i, (if (trees i).isLeft then (2 : ℂ) else 1) *
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun j => branchPointLeg v.1.val (Fin.cast v.1.property.symm j))
        (α i ∘ π) v.1.val.2.coefficient
        (if (trees i).isLeft then chartCellDisplacement v.2 else v.2) (x i ∘ π)
  have h (i : Fin r) :
      (L i).value (2 * (d i + 1)) (fun k => (α i k, JetMultiIndex.zero)) (x i) =
        ∑ π, (π.sign : ℂ) * f i π := hFull i (d i) (α i) (x i)
  simp only [h]
  calc
    _ = ∑ σ : (i : Fin r) → Equiv.Perm (Fin (2 * (d i + 1))),
        ∏ i, (Equiv.Perm.sign (σ i) : ℂ) * f i (σ i) :=
      Fintype.prod_sum (fun i π => (Equiv.Perm.sign π : ℂ) * f i π)
    _ = _ := Finset.sum_congr rfl fun σ _ => Finset.prod_mul_distrib

/-- At fixed incoming leg degrees, charge labels and chart positions,
the mixed shell-one child product is the signed sum over the original
child permutations. Fresh children contribute the even-coset point
series with factor two; inherited children use both physical starts.
The identity holds even when a child label word is unbalanced. -/
theorem printedPreparedShellOne_mixedChildProduct_eq_signed_points {r : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (trees : Fin r → Unit ⊕ ShellTree 0)
    (d : Fin r → ℕ)
    (α : ∀ i, Fin (2 * (d i + 1)) → Fin 4)
    (x : ∀ i, Fin (2 * (d i + 1)) → Position) :
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let L (i : Fin r) := printedPreparedSampledChildKernel D a 0 s w z (trees i)
    let P (i : Fin r) := PrintedPreparedChildSector a 0 s w z (trees i) (2 * d i + 1) × Position
    (∏ i, (L i).value (2 * (d i + 1)) (fun j => (α i j, JetMultiIndex.zero)) (x i)) =
      ∑ σ : (i : Fin r) → Equiv.Perm (Fin (2 * (d i + 1))),
        (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
          ∏ i, ∑' v : P i, (if (trees i).isLeft then (2 : ℂ) else 1) *
            printedPreparedUnpinnedPointRow D 1
              (fun j => branchPointLeg v.1.val (Fin.cast v.1.property.symm j))
              (α i ∘ σ i) v.1.val.2.coefficient
              (if (trees i).isLeft then chartCellDisplacement v.2 else v.2)
              (x i ∘ σ i) := by
  intro s L P
  exact printedPreparedMixedChildProduct_eq_signed_points_of_coefficients D a s w z trees
    (fun i => printedPreparedSampledTopChild_fullCoefficient D a w z (trees i)) d α x

end TiltedIsing.Impl.Reference.GMT17Printed
