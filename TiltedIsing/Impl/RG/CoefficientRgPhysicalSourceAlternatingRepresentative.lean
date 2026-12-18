-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickAlternatedForm
import Mathlib.Tactic

/-! # Exterior alternation of physical source representatives -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Equality of the ordered retained tests passes through the signed exterior
projection. Each test permutation is evaluated with its own ordered fields,
and a common normalization scalar survives the projection (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingPairing_eq_smul_of_ordered
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (F W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (φ : JetLowFamily R n) (c : ℂ) :
    let T (π : Equiv.Perm (Fin n)) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
      ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)
    (∀ π α, Summable (fun x => F α x * T π α x)) →
    (∀ π α, Summable (fun x => W α x * T π α x)) →
    (∀ π α, (∑' x, F α x * T π α x) = c * ∑' x, W α x * T π α x) →
    (∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternating F α x * ∏ i, φ.jetValue i (α i) (x i)) =
      c * ∑ α : Fin n → JetLeg, ∑' x,
        jetKernelOneStepAlternating W α x * ∏ i, φ.jetValue i (α i) (x i) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  subst n
  intro T hF hW htest
  rw [jetWickAlternatedForm_eq_ordered_tests F φ hF,
    jetWickAlternatedForm_eq_ordered_tests W φ hW]
  change _ * (∑ π : Equiv.Perm (Fin (k + 2)), (Equiv.Perm.sign π : ℂ) *
      ∑ α : Fin (k + 2) → JetLeg, ∑' x, F α x * T π α x) =
    c * (_ * ∑ π : Equiv.Perm (Fin (k + 2)), (Equiv.Perm.sign π : ℂ) *
      ∑ α : Fin (k + 2) → JetLeg, ∑' x, W α x * T π α x)
  simp_rw [htest, ← Finset.mul_sum]
  rw [mul_left_comm c]
  congr 1
  calc
    _ = ∑ π : Equiv.Perm (Fin (k + 2)), c * ((Equiv.Perm.sign π : ℂ) *
        ∑ α : Fin (k + 2) → JetLeg, ∑' x, W α x * T π α x) :=
      Finset.sum_congr rfl fun π _ => mul_left_comm _ _ _
    _ = _ := (Finset.mul_sum _ _ _).symm

end TiltedIsing.Impl.RG
