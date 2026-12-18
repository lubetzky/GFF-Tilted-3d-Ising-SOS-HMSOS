-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickAlternatedForm
import Mathlib.Tactic

/-! # Absolute retained tests after exterior projection -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Permuted ordered tests control absolute convergence of the exterior
projection on any retained label word (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRGAlternatingPairing_summable_of_ordered
    {n : ℕ} {R : ℝ} (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (φ : JetLowFamily R n)
    (h : ∀ (π : Equiv.Perm (Fin n)) (α : Fin n → JetLeg),
      Summable (fun x => F α x *
        ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)))
    (α : Fin n → JetLeg) :
    Summable (fun x => jetKernelOneStepAlternating F α x *
      ∏ i, φ.jetValue i (α i) (x i)) := by
  classical
  let T (π : Equiv.Perm (Fin n)) (x : Fin n → ℤ × ℤ) :=
    F (α ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (α i) (x i)
  have hs (π : Equiv.Perm (Fin n)) : Summable (T π) := by
    have hcomp := (h π (α ∘ π)).comp_injective
      (jetOccurrencePermute (A := ℤ × ℤ) π).injective
    apply hcomp.congr
    intro x
    dsimp only [Function.comp_apply, T]
    congr 1
    exact Equiv.prod_comp π (fun i => φ.jetValue i (α i) (x i))
  have hsum : Summable (fun x => ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℂ) * T π x) :=
    summable_sum (fun π _ => (hs π).mul_left (Equiv.Perm.sign π : ℂ))
  exact (hsum.mul_left ((n.factorial : ℂ)⁻¹)).congr fun x => by
    simp only [T, jetKernelOneStepAlternating, Finset.sum_mul, mul_assoc]

end TiltedIsing.Impl.RG
