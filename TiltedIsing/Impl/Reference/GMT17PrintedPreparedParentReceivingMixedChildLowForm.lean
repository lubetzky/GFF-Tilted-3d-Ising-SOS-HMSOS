-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildValue
import Mathlib.Tactic

/-! # The balanced tested form of a sampled inherited child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed sampled coefficient, including all charges, can be tested
by summing the original prepared points first. The D4 majorant controls
the sum on the whole incoming packet support. -/
theorem printedPreparedSampledChildKernel_ordered_lowTest_inherited_of_coefficient
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (n : ℕ)
    (α : Fin (n + 1) → Fin 4)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) (n + 1)) (hφ : φ.SummableFirst)
    (hvalue : let P := PrintedPreparedChildSector a j s w z (.inr τ) n × Position
      let leg (p : P) (i : Fin (n + 1)) := branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
      ∀ x : Fin (n + 1) → Position,
        (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
          (n + 1) (fun i => (α i, JetMultiIndex.zero)) x =
          ∑ π : Equiv.Perm (Fin (n + 1)), (π.sign : ℂ) * ∑' p : P,
            printedPreparedUnpinnedPointRow D (j + 1) (leg p) (α ∘ π)
              p.1.val.2.coefficient p.2 (x ∘ π)) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) n × Position
    let leg (p : P) (i : Fin (n + 1)) := branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
    (∑' x : Fin (n + 1) → Position,
      (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
        (n + 1) (fun i => (α i, JetMultiIndex.zero)) x *
      ∏ i, φ.jetValue i (α i, JetMultiIndex.zero) (x i)) =
      ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℂ) *
        ∑' p : P, p.1.val.2.coefficient * ∏ i,
          preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2 := by
  classical
  intro P leg
  let X := Fin (n + 1) → Position
  let packet (x : X) := ∏ i, φ.jetValue i (α i, JetMultiIndex.zero) (x i)
  let V (π : Equiv.Perm (Fin (n + 1))) (p : P) (x : X) :=
    printedPreparedUnpinnedPointRow D (j + 1) (leg p) (α ∘ π) p.1.val.2.coefficient p.2 (x ∘ π)
  let T (π : Equiv.Perm (Fin (n + 1))) (p : P) (x : X) :=
    printedPreparedUnpinnedPointRow D (j + 1) (leg p ∘ π.symm) α p.1.val.2.coefficient p.2 x *
      packet x
  let Q (π : Equiv.Perm (Fin (n + 1))) (p : P) :=
    p.1.val.2.coefficient * ∏ i, preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2
  have hT (π) (p : P) (x : X) : V π p x * packet x = T π p x := by
    unfold V T printedPreparedUnpinnedPointRow
    congr 2
    let F (i : Fin (n + 1)) := preparedParentSampledFastField D (j + 1) (α i)
      (printedFieldTranslate p.2 (planeFieldAt (leg p (π.symm i)))) ![(x i).1, (x i).2]
    calc
      _ = ∏ i, F (π i) := by
        apply Finset.prod_congr rfl
        simp only [F, Function.comp_apply, Equiv.symm_apply_apply, implies_true]
      _ = _ := Equiv.prod_comp π F
  have hsum (π) : Summable (fun v : P × X => ‖T π v.1 v.2‖) ∧
      HasSum (Q π) (∑' x, ∑' p, T π p x) :=
    printedPreparedInheritedChild_ordered_hasSum D a j s hZ hD w z τ n α φ hφ π.symm
  let A (π : Equiv.Perm (Fin (n + 1))) (x : X) := ∑' p : P, T π p x
  have hA (π) : Summable (A π) := by
    have h := (hsum π).1.of_norm.prod_symm
    exact (h.hasSum.prod_fiberwise (fun x => (h.prod_factor x).hasSum)).summable
  have htested (x : X) :
      (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
        (n + 1) (fun i => (α i, JetMultiIndex.zero)) x * packet x =
      ∑ π, (Equiv.Perm.sign π : ℂ) * A π x := by
    rw [hvalue x, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π _
    change ((Equiv.Perm.sign π : ℂ) * ∑' p, V π p x) * packet x =
      (Equiv.Perm.sign π : ℂ) * A π x
    rw [mul_assoc, ← tsum_mul_right]
    exact congrArg ((Equiv.Perm.sign π : ℂ) * ·) (tsum_congr fun p => hT π p x)
  change (∑' x : X, _ * packet x) = ∑ π, (Equiv.Perm.sign π : ℂ) * ∑' p, Q π p
  simp_rw [htested]
  rw [Summable.tsum_finsetSum fun π _ => (hA π).mul_left (Equiv.Perm.sign π : ℂ)]
  simp only [tsum_mul_left]
  exact Finset.sum_congr rfl fun π _ =>
    congrArg ((Equiv.Perm.sign π : ℂ) * ·) (hsum π).2.tsum_eq.symm

/-- In each balanced sector, the sampled child's ordered chart pairing
is the full signed exterior sum of the original prepared point words
on the common incoming plateau. The normalization of the full low
form is the external factorial in `JetKernel.lowForm`. -/
theorem printedPreparedSampledChildKernel_ordered_lowTest_inherited
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (n : ℕ)
    (α : Fin (n + 1) → Fin 4) (hα : InfraredBalancedLabels α) (hn : 2 ≤ n + 1)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) (n + 1)) (hφ : φ.SummableFirst) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) n × Position
    let leg (p : P) (i : Fin (n + 1)) := branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
    (∑' x : Fin (n + 1) → Position,
      (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
        (n + 1) (fun i => (α i, JetMultiIndex.zero)) x *
      ∏ i, φ.jetValue i (α i, JetMultiIndex.zero) (x i)) =
      ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℂ) *
        ∑' p : P, p.1.val.2.coefficient * ∏ i,
          preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2 := by
  apply printedPreparedSampledChildKernel_ordered_lowTest_inherited_of_coefficient
    D a j s hZ hD w z τ n α φ hφ
  exact printedPreparedSampledChildKernel_value_inherited D a j s hZ hD w z τ n α hα hn

private theorem sampledChild_value_zero_of_jet
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (m : ℕ) (α : Fin (m + 2) → JetLeg)
    (hα : ¬ ∀ i, (α i).2 = JetMultiIndex.zero)
    (x : Fin (m + 2) → Position) :
    (printedPreparedSampledChildKernel D a j s w z t).value (m + 2) α x = 0 := by
  let F := printedPreparedSampledChildRelative D a j s w z t
  change jetAntisymmetrize (jetRestoreRelative chartCellFermi F) (m + 2) α x = 0
  have hp (π : Equiv.Perm (Fin (m + 2))) : ¬ ∀ i, ((α ∘ π) i).2 = JetMultiIndex.zero := by
    intro h
    exact hα fun i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (π.symm i)
  have hzero (π : Equiv.Perm (Fin (m + 2))) :
      jetRestoreRelative chartCellFermi F (m + 2) (α ∘ π) (x ∘ π) = 0 := by
    simp only [jetRestoreRelative, F, printedPreparedSampledChildRelative,
      ite_eq_right (hp π), zero_mul, ite_self]
  simp only [jetAntisymmetrize, hzero, mul_zero, Finset.sum_const_zero]

open Classical in
/-- The inherited sampled kernel's full incoming low form is the
original signed point series summed over balanced charge words, with
one external factorial. This identity tests arbitrary low families
with an absolutely summable first factor on the incoming plateau. -/
theorem printedPreparedSampledChildKernel_lowForm_inherited
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (m : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) (m + 2)) (hφ : φ.SummableFirst) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (m + 1) × Position
    let leg (p : P) (i : Fin (m + 2)) := branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).lowForm m φ =
      ((m + 2).factorial : ℂ)⁻¹ *
        ∑ α : Fin (m + 2) → Fin 4, if InfraredBalancedLabels α then
          ∑ π : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign π : ℂ) *
            ∑' p : P, p.1.val.2.coefficient * ∏ i,
              preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2
        else 0 := by
  classical
  intro P leg
  let K := printedPreparedSampledChildKernel D a j s w z (.inr τ)
  let F (b : Fin (m + 2) → JetLeg) :=
    ∑' x : Fin (m + 2) → Position, K.value (m + 2) b x * ∏ i, φ.jetValue i (b i) (x i)
  let e : (Fin (m + 2) → Fin 4) ↪ (Fin (m + 2) → JetLeg) :=
    ⟨fun α i => (α i, JetMultiIndex.zero), fun _ _ h => funext fun i => congrArg
      (fun b : Fin (m + 2) → JetLeg => (b i).1) h⟩
  have hF (b : Fin (m + 2) → JetLeg) (hb : b ∉ Finset.univ.map e) : F b = 0 := by
    have hb' : ¬ ∀ i, (b i).2 = JetMultiIndex.zero := by
      intro h
      exact hb (Finset.mem_map.mpr ⟨fun i => (b i).1, Finset.mem_univ _, funext fun i =>
        Prod.ext rfl (h i).symm⟩)
    unfold F
    simp only [K, sampledChild_value_zero_of_jet D a j s w z (.inr τ) m b hb', zero_mul, tsum_zero]
  change _ * (∑ b, F b) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun b _ => hF b),
    Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : InfraredBalancedLabels α
  · rw [ite_eq_left hα]
    exact printedPreparedSampledChildKernel_ordered_lowTest_inherited
      D a j s hZ hD w z τ (m + 1) α hα (by omega) φ hφ
  · rw [ite_eq_right hα]
    have hzero (x : Fin (m + 2) → Position) : K.value (m + 2) (e α) x = 0 :=
      K.support _ _ (fun h => hα h.2.2) x
    simp only [F, hzero, zero_mul, tsum_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
