-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildPhysicalStarts
import Mathlib.Tactic

/-! # Actual word coefficients in balanced sectors of the sampled child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- On a balanced zero-jet sector, the assembled inherited kernel
has exactly the signed exterior sum of the complete physical-start
series. The incoming factorial in the relative row cancels the
factorial of the chart's exterior projection. -/
theorem printedPreparedSampledChildKernel_value_inherited
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (n : ℕ)
    (α : Fin (n + 1) → Fin 4) (hα : InfraredBalancedLabels α)
    (hn : 2 ≤ n + 1) (x : Fin (n + 1) → Position) :
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
      (n + 1) (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℂ) *
        ∑' v : PrintedPreparedChildSector a j s w z (.inr τ) n × Position,
          printedPreparedUnpinnedPointRow D (j + 1)
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π) := by
  let F := printedPreparedSampledChildRelative D a j s w z (.inr τ)
  let labels (i : Fin (n + 1)) : JetLeg := (α i, JetMultiIndex.zero)
  let c := ((n + 1).factorial : ℂ)
  let P := PrintedPreparedChildSector a j s w z (.inr τ) n
  let U (π : Equiv.Perm (Fin (n + 1))) (v : P × Position) :=
    printedPreparedUnpinnedPointRow D (j + 1)
      (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
      (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π)
  have he : Even (n + 1) := by
    obtain ⟨m, hm⟩ := infraredBalancedLabels_even α hα
    exact even_iff_two_dvd.mpr ⟨m, hm⟩
  have h (π : Equiv.Perm (Fin (n + 1))) :
      jetRestoreRelative chartCellFermi F (n + 1) (labels ∘ π) (x ∘ π) =
        c * ∑' v, U π v := by
    have hbal := (jetBalanced_comp labels π).mpr hα
    have hf := printedPreparedInheritedChildCoefficient_hasSum_physical D a j s hZ hD
      w z τ n (α ∘ π) (x ∘ π)
    change HasSum (U π) _ at hf
    rw [hf.tsum_eq]
    have hcond : 2 ≤ n + 1 ∧ Even (n + 1) ∧
        InfraredBalancedLabels (fun i => ((labels ∘ π) i).1) := ⟨hn, he, hbal⟩
    change jetRestoreRelative chartCellFermi F n.succ (labels ∘ π) (x ∘ π) = _
    simp only [jetRestoreRelative, if_pos hcond]
    unfold F printedPreparedSampledChildRelative
    simp only [Function.comp_apply, labels, forall_const, if_true, Sum.isLeft_inr, Bool.false_eq_true,
      if_false, mul_assoc, c]
    rfl
  change c⁻¹ * (∑ π, (Equiv.Perm.sign π : ℂ) *
    jetRestoreRelative chartCellFermi F (n + 1) (labels ∘ π) (x ∘ π)) = _
  simp_rw [h, mul_left_comm (↑(Equiv.Perm.sign _) : ℂ) c, ← Finset.mul_sum]
  have hc : c ≠ 0 := by dsimp only [c]; exact_mod_cast Nat.factorial_ne_zero (n + 1)
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
