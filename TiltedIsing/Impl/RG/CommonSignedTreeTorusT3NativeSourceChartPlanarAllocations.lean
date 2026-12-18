-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Signed centered allocations in a planar contraction -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The raw planar contraction at a fixed datum splits over the nonempty
source allocations. Each allocation is summed with its own signed covariance
factor and the same retained antisymmetrization. -/
theorem jetKernelOneStepAlternatingContraction_centered_eq_allocations_of_summable
    {L X : Type*} {k q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin k) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (B S : (i : Fin k) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    let input (m : Fin k → Bool) (i : Fin k) := if m i then S i else B i
    let term K (π : Equiv.Perm (Fin n)) (z : Fin (q + q) → L × X) :=
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
    (∀ m π, Summable (term (input m) π)) →
    jetKernelOneStepAlternatingContraction a g (fun i => B i + S i) α x -
      jetKernelOneStepAlternatingContraction a g B α x =
      ∑ m ∈ Finset.univ.erase (fun _ => false),
        jetKernelOneStepAlternatingContraction a g (input m) α x := by
  intro input term hsum
  have hterm (π : Equiv.Perm (Fin n)) (z : Fin (q + q) → L × X) :
      term (fun i => B i + S i) π z = ∑ m, term (input m) π z := by
    let y := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
    let f (i : Fin k) (m : Bool) := (if m then S i else B i)
      (fun j => (y ((a.words i).get j)).1) (fun j => (y ((a.words i).get j)).2)
    dsimp only [term, jetKernelOneStepInputProduct]
    rw [← Finset.sum_mul]
    congr 1
    change _ = ∑ m : Fin k → Bool, ∏ i, f i (m i)
    rw [← Fintype.prod_sum f]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, y, add_comm]
  have hcontract (π : Equiv.Perm (Fin n)) :
      jetKernelOneStepContraction a g (fun i => B i + S i) (α ∘ π) (x ∘ π) =
        ∑ m, jetKernelOneStepContraction a g (input m) (α ∘ π) (x ∘ π) := by
    change (∑' z, term (fun i => B i + S i) π z) = ∑ m, ∑' z, term (input m) π z
    simp_rw [hterm]
    exact Summable.tsum_finsetSum (fun m _ => hsum m π)
  have hall :
      jetKernelOneStepAlternatingContraction a g (fun i => B i + S i) α x =
        ∑ m, jetKernelOneStepAlternatingContraction a g (input m) α x := by
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, hcontract, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hall, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ => false))]
  simp [input]

end TiltedIsing.Impl.RG
